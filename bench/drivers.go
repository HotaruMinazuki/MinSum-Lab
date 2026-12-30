package main

import (
	"bytes"
	"errors"
	"fmt"
	"runtime/debug"
	"sort"

	"github.com/cockroachdb/pebble"
	kv "minsumkv"
)

type Config struct {
	Engine, Path, Policy                             string
	WorkingSetMiB, SampleEvery, MapMiB               int
	MemBytes, CacheBytes, BlockBytes, MaxRuns, FanIn int
	UnitBytes                                        uint64
	TempBytes, MergeRate, WALBytes                   int64
}
type pair struct{ k, v []byte }
type operation struct {
	kind            string
	items           []kv.Op
	key, start, end []byte
	limit           int
}
type driver interface {
	write([]kv.Op) error
	get([]byte) ([]pair, error)
	scan(start, end []byte, limit int, visit func([]byte, []byte)) error
	close() error
	metrics() any
}

// In this package a separate file can register another strategy in init()
// without changing the trace reader, instrumentation or benchmark semantics.
var policies = map[string]func(Config) kv.Policy{
	"adaptive": func(c Config) kv.Policy { return kv.AdaptiveBinary{BytesPerUnit: c.UnitBytes} },
	"none":     func(c Config) kv.Policy { return nil },
}

// Optional C bindings register at build time. Ordinary builds use only Go.
type adapter struct {
	open    func(Config) (driver, error)
	options func(Config) map[string]any
	version string
}

var adapters = map[string]adapter{}

func (c Config) options() map[string]any {
	if a, ok := adapters[c.Engine]; ok {
		return a.options(c)
	}
	m := map[string]any{"single_client": true}
	if c.Engine == "oracle" {
		return m
	}
	m["memtable_budget_bytes"] = c.MemBytes
	m["block_cache_budget_bytes"] = c.CacheBytes
	m["block_bytes"] = c.BlockBytes
	m["max_concurrent_compactions"] = 1
	if c.Engine == "pebble" {
		m["memtable_size"] = c.MemBytes / 2
		m["memtable_stop_writes_threshold"] = 2
	} else {
		m["policy"] = c.Policy
		mapped, filter, metered := c.readerSettings()
		indexed, heads, retire := c.directorySettings()
		m["skip_shadowed"], m["hold_recent"], m["protect_base"] = c.churnSettings()
		m["row_index"] = indexed
		m["head_budget_bytes"] = heads
		m["retire_stale_runs"] = retire
		m["read_only_maps"] = mapped
		m["ephemeral_filter_bits_per_key"] = filter
		m["meter_point_reads"] = metered
		m["unit_bytes"] = c.UnitBytes
		m["max_runs"] = c.MaxRuns
		m["max_merge_runs"] = c.FanIn
		m["max_temp_bytes"] = c.TempBytes
		m["max_wal_bytes"] = c.WALBytes
		if c.WALBytes == 0 {
			m["max_wal_bytes"] = 2 * c.MemBytes
		}
		m["memtable_index"] = "hash+avl"
		m["merge_rate_bytes_per_second"] = c.MergeRate
		m["drop_tombstones_on_full_merge"] = true
		m["background"] = c.Policy != "none"
		if factory, ok := policies[c.Policy]; ok {
			if _, capped := factory(c).(*kv.Deadline); capped {
				m["input_bytes_limit"] = uint64(c.TempBytes) / 2
			}
		}
	}
	return m
}
func (c Config) version() string {
	if a, ok := adapters[c.Engine]; ok {
		return a.version
	}
	if c.Engine == "oracle" {
		return "sorted-map/1"
	}
	if c.Engine == "mskv" {
		return "local/mskv1-churn"
	}
	if info, ok := debug.ReadBuildInfo(); ok {
		for _, dep := range info.Deps {
			if dep.Path == "github.com/cockroachdb/pebble" {
				return dep.Version
			}
		}
	}
	return "see go.mod"
}
func (c Config) open() (driver, error) {
	if c.Engine == "oracle" {
		return &oracle{values: map[string][]byte{}}, nil
	}
	if c.MemBytes < 65536 || c.MemBytes%2 != 0 || c.CacheBytes <= 0 || c.BlockBytes < 128 {
		return nil, errors.New("invalid memory or block parameters")
	}
	if a, ok := adapters[c.Engine]; ok {
		return a.open(c)
	}
	switch c.Engine {
	case "mskv":
		factory, ok := policies[c.Policy]
		if !ok {
			return nil, fmt.Errorf("unknown policy %q", c.Policy)
		}
		policy := factory(c)
		mapped, filter, metered := c.readerSettings()
		indexed, heads, retire := c.directorySettings()
		skip, hold, base := c.churnSettings()
		d, err := kv.Open(c.Path, kv.Options{
			SkipShadowed: skip, HoldRecent: hold, ProtectBase: base,
			RowIndex: indexed, HeadBytes: heads, RetireStale: retire,
			MemTableBytes: c.MemBytes, BlockBytes: c.BlockBytes, CacheBytes: c.CacheBytes, MaxWALBytes: c.WALBytes,
			MaxRuns: c.MaxRuns, MaxMergeRuns: c.FanIn, MaxTempBytes: c.TempBytes,
			MergeBytesPerSecond: c.MergeRate, Policy: policy, Background: policy != nil,
			DropTombstonesOnFullMerge: true, ReadOnlyMaps: mapped, FilterBitsPerKey: filter, MeterPointReads: metered,
		})
		if err != nil {
			return nil, err
		}
		return &local{d, policy}, nil
	case "pebble":
		cache := pebble.NewCache(int64(c.CacheBytes))
		defer cache.Unref()
		o := &pebble.Options{Cache: cache, MemTableSize: uint64(c.MemBytes / 2),
			MemTableStopWritesThreshold: 2, MaxConcurrentCompactions: func() int { return 1 },
			Levels: []pebble.LevelOptions{{BlockSize: c.BlockBytes, Compression: pebble.NoCompression}}}
		o.EnsureDefaults()
		for i := 0; i < 7; i++ {
			if o.Level(i).Compression != pebble.NoCompression || o.Level(i).BlockSize != c.BlockBytes {
				return nil, fmt.Errorf("unexpected level %d compression or block size", i)
			}
		}
		d, err := pebble.Open(c.Path, o)
		if err != nil {
			return nil, err
		}
		return &peb{d}, nil
	}
	return nil, fmt.Errorf("unknown engine %q", c.Engine)
}

type local struct {
	d *kv.DB
	p kv.Policy
}

func (l *local) write(ops []kv.Op) error { return l.d.Write(ops) }
func (l *local) get(k []byte) ([]pair, error) {
	v, e := l.d.Get(k)
	if errors.Is(e, kv.ErrNotFound) {
		return nil, nil
	}
	if e != nil {
		return nil, e
	}
	return []pair{{k, v}}, nil
}
func (l *local) scan(a, b []byte, n int, visit func([]byte, []byte)) error {
	count := 0
	return l.d.Scan(a, b, func(k, v []byte) bool {
		visit(k, v)
		count++
		return n < 0 || count < n
	})
}
func (l *local) close() error {
	err := l.d.Close()
	if err != nil {
		return err
	}
	s := l.d.Stats()
	if s.BackgroundError != "" || s.CleanupError != "" {
		return fmt.Errorf("maintenance failure: %s %s", s.BackgroundError, s.CleanupError)
	}
	return nil
}
func (l *local) metrics() any {
	if plan, ok := l.p.(*kv.Deadline); ok {
		return struct {
			kv.Stats
			Scheduling kv.DeadlineStats
		}{l.d.Stats(), plan.Stats()}
	}
	return l.d.Stats()
}

type peb struct{ d *pebble.DB }

func (p *peb) write(ops []kv.Op) error {
	batch := p.d.NewBatch()
	for _, op := range ops {
		var err error
		if op.Delete {
			err = batch.Delete(op.Key, nil)
		} else {
			err = batch.Set(op.Key, op.Value, nil)
		}
		if err != nil {
			batch.Close()
			return err
		}
	}
	err := batch.Commit(pebble.Sync)
	closeErr := batch.Close()
	if err != nil {
		return err
	}
	return closeErr
}
func (p *peb) get(k []byte) ([]pair, error) {
	v, closer, err := p.d.Get(k)
	if errors.Is(err, pebble.ErrNotFound) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	copyV := bytes.Clone(v)
	if err = closer.Close(); err != nil {
		return nil, err
	}
	return []pair{{k, copyV}}, nil
}
func (p *peb) scan(a, b []byte, n int, visit func([]byte, []byte)) error {
	it, err := p.d.NewIter(&pebble.IterOptions{LowerBound: a, UpperBound: b})
	if err != nil {
		return err
	}
	count := 0
	for ok := it.First(); ok; ok = it.Next() {
		v, e := it.ValueAndErr()
		if e != nil {
			it.Close()
			return e
		}
		visit(bytes.Clone(it.Key()), bytes.Clone(v))
		count++
		if n >= 0 && count >= n {
			break
		}
	}
	return errors.Join(it.Error(), it.Close())
}
func (p *peb) close() error { return p.d.Close() }
func (p *peb) metrics() any {
	m := p.d.Metrics()
	var flush, compact, read uint64
	for _, level := range m.Levels {
		flush += level.BytesFlushed
		compact += level.BytesCompacted
		read += level.BytesRead
	}
	return map[string]any{
		"WALBytes": m.WAL.BytesWritten, "FlushBytes": flush, "MergeBytes": compact,
		"MergeReadBytes": read, "ReadAmpSnapshot": m.ReadAmp(), "DiskSpaceUsage": m.DiskSpaceUsage(),
		"Merges": m.Compact.Count, "Flushes": m.Flush.Count,
		"MergeDebtEstimate": m.Compact.EstimatedDebt, "MergingBytes": m.Compact.InProgressBytes,
		"MemBytes": m.MemTable.Size, "CacheBytes": m.BlockCache.Size,
		"CacheHits": m.BlockCache.Hits, "CacheMisses": m.BlockCache.Misses,
	}
}

// The reference model deliberately ignores physical organization. It is
// independent of both disk implementations and is not a speed baseline.
type oracle struct {
	values map[string][]byte
	known  map[string]struct{}
	keys   []string
	sorted bool
}

func (o *oracle) write(ops []kv.Op) error {
	for _, op := range ops {
		k := string(op.Key)
		if o.known == nil {
			o.known = make(map[string]struct{})
		}
		// Keep deleted names in the sorted search space. Re-insertion
		// changes the reference value but never duplicates a key.
		if _, known := o.known[k]; !known {
			o.known[k] = struct{}{}
			o.keys = append(o.keys, k)
			o.sorted = false
		}
		if op.Delete {
			delete(o.values, k)
		} else {
			o.values[k] = bytes.Clone(op.Value)
		}

	}
	return nil
}
func (o *oracle) get(k []byte) ([]pair, error) {
	if v, ok := o.values[string(k)]; ok {
		return []pair{{k, bytes.Clone(v)}}, nil
	}
	return nil, nil
}
func (o *oracle) scan(a, b []byte, n int, visit func([]byte, []byte)) error {
	if !o.sorted {
		sort.Strings(o.keys)
		o.sorted = true
	}
	count := 0
	for i := sort.SearchStrings(o.keys, string(a)); i < len(o.keys); i++ {
		k := o.keys[i]
		if b != nil && k >= string(b) {
			break
		}
		v, alive := o.values[k]
		if !alive {
			continue
		}
		visit([]byte(k), bytes.Clone(v))
		count++
		if n >= 0 && count >= n {
			break
		}
	}
	return nil
}
func (o *oracle) close() error { return nil }
func (o *oracle) metrics() any { return map[string]any{} }
