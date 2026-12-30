// Package kv is a disk-backed, single-process research KV store. Sequence
// numbers, not run order, determine visibility after arbitrary-subset merges.
package kv

import (
	"errors"
	"fmt"
	"sort"
	"sync/atomic"
	"time"
)

var (
	ErrNotFound = errors.New("kv: key not found")
	ErrClosed   = errors.New("kv: database is closed")
	ErrLocked   = errors.New("kv: database already open")
	ErrLimit    = errors.New("kv: resource limit exceeded")
	ErrCorrupt  = errors.New("kv: data corruption")
	ErrInvalid  = errors.New("kv: invalid argument")
	ErrStale    = errors.New("kv: selected run no longer exists")
)

const (
	accountPerKey    = 128
	maxKeyBytes      = 65536
	hardMemBytes     = 64 << 20
	maxMetadataBytes = 64 << 20
	maxRunCount      = 256
)

type Options struct {
	MemTableBytes             int   // default 4 MiB. Each batch must fit, including 128 bytes per operation.
	MaxWALBytes               int64 // default 2*MemTableBytes. A single batch frame must fit.
	BlockBytes                int   // target data block size. A larger single record gets its own block.
	CacheBytes                int   // default 8 MiB, negative disables the block cache
	RowIndex                  bool  // optional volatile exact-address table for mapped immutable runs
	HeadBytes                 int   // reserve part of CacheBytes for exact recently flushed key locations
	RetireStale               bool  // retire tracked files once all keys are durably superseded
	SkipShadowed              bool  // omit rows proven obsolete by a newer unselected flush
	HoldRecent                bool  // exclude one hot flush from automatic policy until the next flush
	ProtectBase               bool  // delay automatic rewriting of one large run during hot updates
	MaxRuns                   int   // foreground pressure relief at this many live immutable runs
	MaxMergeRuns              int   // fan-in for the sole active merge
	MaxReaders                int
	MaxTempBytes              int64 // combined new data and index bytes in a compaction
	MergeBytesPerSecond       int64 // combined streaming input and output rate, zero disables pacing
	NoSync                    bool  // only explicit Sync, Flush and Close guarantee a durability barrier
	VerifyOnOpen              bool
	ReadOnlyMaps              bool // mapped, read-only foreground access to immutable file pairs
	FilterBitsPerKey          int  // 0 disables, otherwise a target of 1..20 bits per input record, capped
	MeterPointReads           bool // heuristic read credits based on actual data probes
	Policy                    Policy
	Background                bool             // coalesce notifications and run Policy on one background worker
	DropTombstonesOnFullMerge bool             // safe only when every active on-disk run is selected
	Clock                     func() time.Time // provides TTL time, must be concurrency-safe and nondecreasing
}

func (o Options) defaults() (Options, error) {
	if o.MemTableBytes == 0 {
		o.MemTableBytes = 4 << 20
	}
	if o.MaxWALBytes == 0 {
		o.MaxWALBytes = 2 * int64(o.MemTableBytes)
	}
	if o.BlockBytes == 0 {
		o.BlockBytes = 32 << 10
	}
	if o.CacheBytes == 0 {
		o.CacheBytes = 8 << 20
	}
	if o.MaxRuns == 0 {
		o.MaxRuns = 32
	}
	if o.MaxMergeRuns == 0 {
		o.MaxMergeRuns = min(8, o.MaxRuns)
	}
	if o.MaxReaders == 0 {
		o.MaxReaders = 8
	}
	if o.MaxTempBytes == 0 {
		o.MaxTempBytes = 1 << 30
	}
	if o.Clock == nil {
		o.Clock = time.Now
	}
	if (o.RowIndex && !o.ReadOnlyMaps) || o.HeadBytes < 0 || o.HeadBytes > min(hardMemBytes, max(0, o.CacheBytes)) || ((o.RetireStale || o.SkipShadowed || o.HoldRecent) && o.HeadBytes == 0) ||
		o.FilterBitsPerKey < 0 || o.FilterBitsPerKey > 20 || o.MemTableBytes < 512 || o.MemTableBytes > hardMemBytes || o.MaxWALBytes < frameHeader+recordHeader ||
		o.BlockBytes < 128 || o.BlockBytes > hardMemBytes || o.MaxRuns < 2 ||
		o.MaxRuns > maxRunCount || o.MaxMergeRuns < 2 || o.MaxMergeRuns > o.MaxRuns ||
		o.MaxReaders < 1 || o.MaxReaders > 1024 || o.MaxTempBytes < 1 || o.MergeBytesPerSecond < 0 {
		return o, fmt.Errorf("%w: check memory, fan-in and pacing limits", ErrInvalid)
	}
	return o, nil
}

// Op is one operation in an atomic Write. TTL zero means no expiration.
// A delete carries neither a value nor TTL. Zero-length keys and values are valid.
type Op struct {
	Key, Value []byte
	Delete     bool
	TTL        time.Duration
}

// RunInfo contains no data-only assumptions about chronology. In particular
// sequence intervals can overlap after a nonadjacent merge.
type RunInfo struct {
	ID, Records, Blocks, MinSeq, MaxSeq, DataBytes, IndexBytes, CreatedTick uint64
}

func (r RunInfo) Bytes() uint64 { return r.DataBytes + r.IndexBytes }

type Snapshot struct {
	Ticks, Reads, Writes, Capacity uint64
	Runs                           []RunInfo // increasing physical creation ID, owned by the caller
	MaxMergeRuns                   int
}

type Policy interface{ Pick(Snapshot) []uint64 }
type PolicyFunc func(Snapshot) []uint64

func (p PolicyFunc) Pick(s Snapshot) []uint64 { return p(s) }

// AdaptiveBinary is a byte-based engineering baseline. One tick is a read
// or a successful nonempty flush. It need not reproduce the abstract algorithm.
type AdaptiveBinary struct{ BytesPerUnit uint64 }

func (p AdaptiveBinary) Pick(s Snapshot) []uint64 {
	unit := p.BytesPerUnit
	if unit == 0 {
		unit = 32 << 10
	}
	if s.Capacity == 0 || s.MaxMergeRuns < 2 {
		return nil
	}
	sort.SliceStable(s.Runs, func(i, j int) bool { return s.Runs[i].Bytes() < s.Runs[j].Bytes() })
	ids := make([]uint64, 0, s.MaxMergeRuns)
	for _, r := range s.Runs {
		if (r.Bytes()-1)/unit >= s.Capacity || len(ids) >= s.MaxMergeRuns {
			break
		}
		ids = append(ids, r.ID)
	}
	if len(ids) < 2 {
		return nil
	}
	return ids
}

// Stats holds cumulative process-local counters and a small set of gauges.
// File bytes count application requests, not SSD physical I/O.
type Stats struct {
	ShadowedRows, ShadowedBytes, ShadowLockMisses                                    uint64
	HeldRun, GuardedRun, GuardBytesLeft                                              uint64
	RecentHolds, BaseHolds, BaseReleases                                             uint64
	RowIndexes, RowChecks, RowHits, RowSkips, RowAbstains, RowCollisions             uint64
	HeadBytes, HeadPeakBytes, HeadKeys, HeadRuns                                     int
	HeadReads, HeadAdmissions, HeadSkips, HeadEvictions, HeadDeferrals               uint64
	ReclaimedRuns, ReclaimedBytes, ReclaimedRows                                     uint64
	MappedRequestBytes, FilterTests, FilterSkips, LowCostPointReads                  uint64
	Writes, Batches, Gets, Scans, Ticks                                              uint64
	UserBytes, WALBytes, FlushBytes, MergeBytes, MetadataBytes                       uint64
	PointProbes, PointBlocks, ScanBlocks, ReadBytes, MergeReadBytes, VerifyReadBytes uint64
	CacheHits, CacheMisses, Flushes, Merges, ForcedMerges, Syncs                     uint64
	DiscardedVersions, DroppedTombstones, RecoveryBatches, TruncatedTailBytes        uint64
	LastSeq, DurableRunSeq, LiveRunBytes                                             uint64
	MemBytes, CacheBytes, Runs                                                       int
	WALSize, ActiveMergeBytes, PeakMergeBytes                                        int64
	PeakWALSize                                                                      int64
	WALTriggeredFlushes                                                              uint64
	BackgroundError, CleanupError                                                    string
	Merging                                                                          bool
}

type counters struct {
	shadowedRows, shadowedBytes, shadowLockMisses                                    atomic.Uint64
	rowIndexes, rowChecks, rowHits, rowSkips, rowAbstains, rowCollisions             atomic.Uint64
	headReads                                                                        atomic.Uint64
	mappedBytes, filterTests, filterSkips, lowCost                                   atomic.Uint64
	writes, batches, gets, scans, ticks, capacity                                    atomic.Uint64
	userBytes, walBytes, flushBytes, mergeBytes, metadataBytes                       atomic.Uint64
	pointProbes, pointBlocks, scanBlocks, readBytes, mergeReadBytes, verifyReadBytes atomic.Uint64
	cacheHits, cacheMisses, flushes, merges, forcedMerges, syncs                     atomic.Uint64
	discarded, dropped, recoveryBatches, truncated                                   atomic.Uint64
	mergeTemp, peakTemp                                                              atomic.Int64
	merging                                                                          atomic.Bool
}

func (c *counters) recordTemp(n int64) {
	c.mergeTemp.Store(n)
	for old := c.peakTemp.Load(); old < n; old = c.peakTemp.Load() {
		if c.peakTemp.CompareAndSwap(old, n) {
			break
		}
	}
}

type record struct {
	key     string
	val     []byte
	seq     uint64
	expires int64
	dead    bool
}

func (r record) charge() int              { return len(r.key) + len(r.val) + accountPerKey }
func (r record) invisible(now int64) bool { return r.dead || (r.expires != 0 && now >= r.expires) }
