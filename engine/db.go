package kv

import (
	"bytes"
	"container/list"
	"errors"
	"fmt"
	"hash/maphash"
	"io"
	"math"
	"os"
	"path/filepath"
	"sort"
	"sync"
	"time"
)

// DB serializes writers. A merge streams from immutable files without holding
// the state lock. The lock order is writer -> maintenance -> mu -> cache.mu.
type DB struct {
	seed                                          maphash.Seed
	path                                          string
	opts                                          Options
	writer                                        sync.Mutex
	maintenance                                   chan struct{}
	mu                                            sync.RWMutex
	closeOnce                                     sync.Once
	closeErr, poisoned, cleanupErr, backgroundErr error
	stop, notify                                  chan struct{}
	worker                                        sync.WaitGroup
	readers                                       chan struct{}
	lock, wal                                     *os.File
	seq, durableSeq, generation, lastID           uint64
	walSize, peakWAL                              int64
	walTriggered                                  uint64
	mem                                           map[string]*memNode
	root                                          *memNode
	memBytes                                      int
	runs                                          []*run
	heads                                         headDirectory
	churn                                         churnWindow
	cache                                         cache
	c                                             counters
	crashHook                                     func(string) // test-only, unset outside same-package test helpers
}

func Open(path string, opts Options) (*DB, error) {
	if path == "" {
		return nil, ErrInvalid
	}
	o, err := opts.defaults()
	if err != nil {
		return nil, err
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, err
	}
	if err = os.MkdirAll(abs, 0700); err != nil {
		return nil, err
	}
	d := &DB{path: abs, opts: o, mem: make(map[string]*memNode), readers: make(chan struct{}, o.MaxReaders),
		stop: make(chan struct{}), notify: make(chan struct{}, 1), maintenance: make(chan struct{}, 1)}
	d.seed = maphash.MakeSeed()
	d.cache.limit = o.CacheBytes - o.HeadBytes
	d.cache.items = make(map[cacheKey]*list.Element)
	d.lock, err = lockFile(d.file(lockName))
	if err != nil {
		return nil, err
	}
	if err = d.load(); err != nil {
		for _, r := range d.runs {
			r.close()
		}
		if d.wal != nil {
			d.wal.Close()
		}
		d.lock.Close()
		return nil, err
	}
	if o.Background && o.Policy != nil {
		d.worker.Add(1)
		go d.work()
	}
	return d, nil
}

func (d *DB) hook(stage string) {
	if d.crashHook != nil {
		d.crashHook(stage)
	}
}
func (d *DB) status() error {
	select {
	case <-d.stop:
		return ErrClosed
	default:
	}
	return d.poisoned
}
func (d *DB) fatal(err error) error {
	d.poisoned = fmt.Errorf("kv: uncertain persistent state, close and reopen: %w", err)
	return d.poisoned
}
func (d *DB) reserve() (uint64, error) {
	if d.lastID == math.MaxUint64 {
		return 0, ErrLimit
	}
	d.lastID++
	return d.lastID, nil
}
func (d *DB) tick() { d.tickInput(false) }
func (d *DB) tickInput(flush bool) {
	t := d.c.ticks.Add(1)
	cap := t & -t
	for old := d.c.capacity.Load(); old < cap; old = d.c.capacity.Load() {
		if d.c.capacity.CompareAndSwap(old, cap) {
			break
		}
	}
	if d.opts.Background && d.opts.Policy != nil {
		if p, ok := d.opts.Policy.(interface{ wants(uint64) bool }); ok && !flush && !p.wants(t) {
			return
		}
		select {
		case d.notify <- struct{}{}:
		default:
		}
	}
}

func (d *DB) Put(key, value []byte) error { return d.Write([]Op{{Key: key, Value: value}}) }
func (d *DB) Delete(key []byte) error     { return d.Write([]Op{{Key: key, Delete: true}}) }
func (d *DB) PutTTL(key, value []byte, ttl time.Duration) error {
	if ttl <= 0 {
		return fmt.Errorf("%w: TTL must be positive", ErrInvalid)
	}
	return d.Write([]Op{{Key: key, Value: value, TTL: ttl}})
}

// Write applies all operations atomically, in argument order. Values are
// copied. A failed I/O barrier may require reopening to learn its outcome.
func (d *DB) Write(ops []Op) error {
	d.writer.Lock()
	defer d.writer.Unlock()
	d.mu.RLock()
	err := d.status()
	used, wal, seq := d.memBytes, d.walSize, d.seq
	d.mu.RUnlock()
	if err != nil || len(ops) == 0 {
		return err
	}
	if uint64(len(ops)) > math.MaxUint64-seq {
		return ErrLimit
	}
	charge, logical := 0, 0
	for _, op := range ops {
		if op.TTL < 0 || (op.Delete && (op.TTL != 0 || len(op.Value) != 0)) {
			return ErrInvalid
		}
		if len(op.Key) > maxKeyBytes || len(op.Value) > d.opts.MemTableBytes {
			return ErrLimit
		}
		charge += len(op.Key) + len(op.Value) + accountPerKey
		logical += len(op.Key) + len(op.Value)
		if charge > d.opts.MemTableBytes {
			return fmt.Errorf("%w: batch exceeds MemTableBytes", ErrLimit)
		}
	}
	frameSize := frameHeader + logical + len(ops)*recordHeader
	if int64(frameSize) > d.opts.MaxWALBytes {
		return fmt.Errorf("%w: batch exceeds MaxWALBytes", ErrLimit)
	}
	walFull := wal > d.opts.MaxWALBytes-int64(frameSize)
	if used+charge > d.opts.MemTableBytes || walFull {
		if err = d.flushData(); err != nil {
			return err
		}
		if walFull {
			d.mu.Lock()
			d.walTriggered++
			d.mu.Unlock()
		}
	}
	now := d.opts.Clock().UnixNano()
	records := make([]record, 0, len(ops))
	frame := make([]byte, frameHeader, frameSize)
	for i, op := range ops {
		r := record{seq: seq + uint64(i) + 1, key: string(op.Key), val: bytes.Clone(op.Value), dead: op.Delete}
		if op.TTL > 0 {
			if now <= 0 || int64(op.TTL) > math.MaxInt64-now {
				return fmt.Errorf("%w: TTL overflows timestamp", ErrInvalid)
			}
			r.expires = now + int64(op.TTL)
		}
		records = append(records, r)
		frame = encodeRecord(frame, r)
	}
	sealFrame(frame, walMagic)
	d.mu.Lock()
	defer d.mu.Unlock()
	if err = d.status(); err != nil {
		return err
	}
	if err = writeAll(d.wal, frame); err != nil {
		return d.fatal(err)
	}
	d.walSize += int64(len(frame))
	d.peakWAL = max(d.peakWAL, d.walSize)
	d.c.walBytes.Add(uint64(len(frame)))
	d.hook("after-wal-append")
	if !d.opts.NoSync {
		if err = d.syncFile(d.wal); err != nil {
			return d.fatal(err)
		}
		d.hook("after-wal-sync")
	}
	for _, r := range records {
		d.apply(r)
	}
	d.c.writes.Add(uint64(len(ops)))
	d.c.batches.Add(1)
	d.c.userBytes.Add(uint64(logical))
	return nil
}

func (d *DB) Sync() error {
	d.writer.Lock()
	defer d.writer.Unlock()
	d.mu.Lock()
	defer d.mu.Unlock()
	if err := d.status(); err != nil {
		return err
	}
	if err := d.syncFile(d.wal); err != nil {
		return d.fatal(err)
	}
	return nil
}

func (d *DB) Flush() error {
	d.writer.Lock()
	defer d.writer.Unlock()
	return d.flushData()
}

// The writer mutex pins mem while readers continue serving the old snapshot.
func (d *DB) flushData() error {
	d.mu.Lock()
	if err := d.status(); err != nil {
		d.mu.Unlock()
		return err
	}
	if len(d.mem) == 0 {
		d.mu.Unlock()
		return nil
	}
	if len(d.runs) >= d.opts.MaxRuns {
		d.mu.Unlock()
		if err := d.relieve(); err != nil {
			return err
		}
		d.mu.Lock()
		if err := d.status(); err != nil {
			d.mu.Unlock()
			return err
		}
	}
	id, err := d.reserve()
	d.mu.Unlock()
	if err != nil {
		return err
	}
	b, err := d.newBuilder(id, d.c.ticks.Load()+1, nil)
	if err != nil {
		return err
	}
	b.initFilter(uint64(len(d.mem)))
	it := seek(d.root, nil, nil)
	for r, ok := it.next(); ok; r, ok = it.next() {
		if err = b.add(r); err != nil {
			b.discard()
			return err
		}
		if d.opts.HeadBytes > 0 {
			// A flush fits a 64 MiB table. Neither ordinal can overflow.
			d.mem[r.key].pos = rowPosition{uint32(b.meta.Blocks), uint32(len(b.offsets) - 1)}
		}
	}
	out, err := b.finish()
	if err != nil {
		b.discard()
		return err
	}
	// Never remove a run during an in-flight merge or policy decision.
	// Readers are pinned by mu. A flush never waits for a merge here.
	canRetire := false
	if d.opts.RetireStale {
		select {
		case d.maintenance <- struct{}{}:
			defer d.release()
			canRetire = true
		default:
		}
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	if err = d.status(); err != nil {
		out.close()
		b.discard()
		return err
	}
	next, retired := d.stageFlush(out, canRetire)
	d.onFlush(next, out)
	sort.Slice(next, func(i, j int) bool { return next[i].ID < next[j].ID })
	if err = d.publish(next, d.seq); err != nil {
		out.close()
		return d.fatal(err)
	}
	if len(retired) > 0 {
		d.hook("before-reclaim")
		for _, r := range retired {
			d.retireRun(r)
			d.heads.reclaimed++
			d.heads.reclaimedBytes += r.Bytes()
			d.heads.reclaimedRows += r.Records
			d.c.discarded.Add(r.Records)
		}
		d.hook("after-reclaim")
	}
	d.hook("before-wal-truncate")
	if err = d.wal.Truncate(0); err != nil {
		return d.fatal(err)
	}
	if _, err = d.wal.Seek(0, io.SeekStart); err != nil {
		return d.fatal(err)
	}
	if err = d.syncFile(d.wal); err != nil {
		return d.fatal(err)
	}
	d.hook("after-wal-truncate")
	d.mem = make(map[string]*memNode)
	d.root = nil
	d.memBytes = 0
	d.walSize = 0
	d.c.flushes.Add(1)
	d.tickInput(true)
	return nil
}

// Close cancels maintenance, waits for active operations, syncs the current
// WAL and releases the process lock. Unflushed values are replayed on Open.
func (d *DB) Close() error {
	d.closeOnce.Do(func() {
		close(d.stop)
		d.worker.Wait()
		d.writer.Lock()
		defer d.writer.Unlock()
		d.maintenance <- struct{}{}
		defer d.release()
		d.mu.Lock()
		defer d.mu.Unlock()
		errs := []error{d.poisoned, d.syncFile(d.wal), d.wal.Close()}
		for _, r := range d.runs {
			errs = append(errs, r.close())
		}
		errs = append(errs, d.lock.Close())
		d.closeErr = errors.Join(errs...)
	})
	return d.closeErr
}

func (d *DB) snapshot() Snapshot {
	s := Snapshot{Ticks: d.c.ticks.Load(), Reads: d.c.gets.Load() + d.c.scans.Load(),
		Writes: d.c.writes.Load(), Capacity: d.c.capacity.Load(), MaxMergeRuns: d.opts.MaxMergeRuns}
	s.Runs = make([]RunInfo, len(d.runs))
	for i, r := range d.runs {
		s.Runs[i] = r.RunInfo
	}
	return s
}
func (d *DB) Snapshot() Snapshot { d.mu.Lock(); defer d.mu.Unlock(); return d.snapshot() }
func (d *DB) Runs() []RunInfo    { return d.Snapshot().Runs }
func (d *DB) Stats() Stats {
	d.mu.RLock()
	defer d.mu.RUnlock()
	c := &d.c
	s := Stats{
		ShadowedRows: c.shadowedRows.Load(), ShadowedBytes: c.shadowedBytes.Load(), ShadowLockMisses: c.shadowLockMisses.Load(),
		HeldRun: d.churn.recent, GuardedRun: d.churn.base, GuardBytesLeft: d.churn.left,
		RecentHolds: d.churn.recentHolds, BaseHolds: d.churn.holds, BaseReleases: d.churn.releases,
		RowIndexes: c.rowIndexes.Load(), RowChecks: c.rowChecks.Load(), RowHits: c.rowHits.Load(), RowSkips: c.rowSkips.Load(), RowAbstains: c.rowAbstains.Load(), RowCollisions: c.rowCollisions.Load(),
		MappedRequestBytes: c.mappedBytes.Load(), FilterTests: c.filterTests.Load(), FilterSkips: c.filterSkips.Load(), LowCostPointReads: c.lowCost.Load(),
		Writes: c.writes.Load(), Batches: c.batches.Load(), Gets: c.gets.Load(), Scans: c.scans.Load(), Ticks: c.ticks.Load(),
		UserBytes: c.userBytes.Load(), WALBytes: c.walBytes.Load(), FlushBytes: c.flushBytes.Load(), MergeBytes: c.mergeBytes.Load(), MetadataBytes: c.metadataBytes.Load(),
		PointProbes: c.pointProbes.Load(), PointBlocks: c.pointBlocks.Load(), ScanBlocks: c.scanBlocks.Load(),
		ReadBytes: c.readBytes.Load(), MergeReadBytes: c.mergeReadBytes.Load(), VerifyReadBytes: c.verifyReadBytes.Load(),
		CacheHits: c.cacheHits.Load(), CacheMisses: c.cacheMisses.Load(), Flushes: c.flushes.Load(),
		Merges: c.merges.Load(), ForcedMerges: c.forcedMerges.Load(), Syncs: c.syncs.Load(),
		DiscardedVersions: c.discarded.Load(), DroppedTombstones: c.dropped.Load(),
		RecoveryBatches: c.recoveryBatches.Load(), TruncatedTailBytes: c.truncated.Load(),
		LastSeq: d.seq, DurableRunSeq: d.durableSeq, MemBytes: d.memBytes, CacheBytes: d.cache.size() + d.heads.used,
		HeadBytes: d.heads.used, HeadPeakBytes: d.heads.peak, HeadKeys: len(d.heads.current), HeadRuns: len(d.heads.watch),
		HeadAdmissions: d.heads.admitted, HeadEvictions: d.heads.evicted, HeadSkips: d.heads.skipped, HeadDeferrals: d.heads.deferred,
		HeadReads: c.headReads.Load(), ReclaimedRuns: d.heads.reclaimed, ReclaimedBytes: d.heads.reclaimedBytes, ReclaimedRows: d.heads.reclaimedRows,
		Runs: len(d.runs), WALSize: d.walSize, ActiveMergeBytes: c.mergeTemp.Load(), PeakMergeBytes: c.peakTemp.Load(), Merging: c.merging.Load(),
		PeakWALSize: d.peakWAL, WALTriggeredFlushes: d.walTriggered,
	}
	for _, r := range d.runs {
		s.LiveRunBytes += r.Bytes()
	}
	if d.backgroundErr != nil {
		s.BackgroundError = d.backgroundErr.Error()
	}
	if d.cleanupErr != nil {
		s.CleanupError = d.cleanupErr.Error()
	}
	return s
}
