package kv

import (
	"errors"
	"hash/maphash"

	"github.com/edsrzf/mmap-go"
)

// Maps cover immutable published data and index files. A foreground caller
// holds DB.mu.RLock until it has copied all user-visible bytes. Maintenance
// and verification deliberately use ordinary ReadAt and checksum validation.
type readViews struct{ data, index mmap.MMap }

func (r *run) mapReadOnly() error {
	data, err := mmap.Map(r.data, mmap.RDONLY, 0)
	if err != nil {
		return err
	}
	idx, err := mmap.Map(r.index, mmap.RDONLY, 0)
	if err != nil {
		return errors.Join(err, data.Unmap())
	}
	r.view = readViews{data, idx}
	return nil
}
func (v *readViews) close() error {
	if v.data == nil {
		return nil
	}
	err := errors.Join(v.data.Unmap(), v.index.Unmap())
	*v = readViews{}
	return err
}

// Bloom filters are bound to a DB instance, immutable and expendable.
// They are generated as records are written and never trusted after reopen.
// Including tombstones matters: a negative must never expose an older value.
// A missing filter, including eviction, falls back to ordinary run lookup.
// off=MaxUint64 cannot denote a real index extent.
func filterKey(id uint64) cacheKey { return cacheKey{id, ^uint64(0), true} }
func (b *builder) initFilter(upper uint64) {
	b.startDirectory(upper)
	bits := uint64(b.d.opts.FilterBitsPerKey)
	capBytes := min(b.d.cache.limit/4, 1<<20)
	if bits == 0 || capBytes < 64 || upper == 0 || upper > uint64(capBytes)*2 {
		return
	}
	// A filter with <4 bits per input could saturate before the flush ends.
	// Skip it rather than displace useful cache data. The estimate may
	// include losers eliminated by a merge, which only affects admission.
	need := min((min(upper, uint64(capBytes)*8)*bits+7)/8, uint64(capBytes))
	b.filter = make([]byte, max(need, 64))
}
func (b *builder) mark(key string) {
	if len(b.filter) == 0 {
		return
	}
	x := maphash.String(b.d.seed, key)
	step := (x >> 32) | 1
	for i := 0; i < 7; i++ {
		bit := x % (8 * uint64(len(b.filter)))
		b.filter[bit>>3] |= 1 << (bit & 7)
		x += step
	}
}

func (d *DB) rejects(id uint64, hash uint64) bool {
	p := d.cache.get(filterKey(id))
	if p == nil {
		return false
	}
	d.c.filterTests.Add(1)
	step := (hash >> 32) | 1
	for i := 0; i < 7; i++ {
		bit := hash % (8 * uint64(len(p)))
		if p[bit>>3]&(1<<(bit&7)) == 0 {
			d.c.filterSkips.Add(1)
			return true
		}
		hash += step
	}
	return false
}

// A point read hitting at most one data candidate has little removable I/O.
// Credit one tick per 16 such reads for non-I/O work. Reads that probe
// multiple candidates and all range operations get a full tick. This
// feedback depends on the chosen layout and is outside the Min-Sum theorem.
func (d *DB) pointTick(probes int) {
	if d.opts.MeterPointReads && probes < 2 && d.c.lowCost.Add(1)%16 != 0 {
		return
	}
	d.tick()
}
