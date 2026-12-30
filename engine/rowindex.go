package kv

import (
	"bytes"
	"hash/maphash"
	"math"
)

// A voluntary per-run lookup table, rebuilt only while encoding a new run.
// Each slot stores a fingerprint, offset, length and checksum of one encoded
// row. Only rows named by the table are read on a successful hit. Verify,
// merge and scans always check full disk blocks via their original index.
//
// No persisted format change. Losing any table falls back to Bloom and the
// ordinary search. A bounded probe chain can abstain, never silently omit a
// key. Markers participate exactly as values do.
const rowSlotBytes = 16
const probeLimit = 32

func rowKey(id uint64) cacheKey { return cacheKey{id, ^uint64(1), true} }

// Reserve within the shared cache, including while the private table is
// being built. At most one foreground flush and one merge can be active.
func (b *builder) startDirectory(upper uint64) {
	if !b.d.opts.RowIndex || upper == 0 {
		return
	}
	c := &b.d.cache
	maxCharge := min(c.limit-c.limit/8, 16<<20)
	if maxCharge < 512 || upper > uint64(maxCharge/rowSlotBytes) {
		return
	}
	slots := max(16, (3*int(upper)+1)/2)
	charge := slots*rowSlotBytes + 128
	if charge > maxCharge {
		return
	}
	c.mu.Lock()
	if charge > c.limit-c.pending {
		c.mu.Unlock()
		return
	}
	c.makeRoom(charge)
	c.used += charge
	c.pending += charge
	c.mu.Unlock()
	b.directory = make([]byte, slots*rowSlotBytes)
}

func (b *builder) finishDirectory(commit bool) {
	p := b.directory
	if p == nil {
		return
	}
	b.directory = nil
	c := &b.d.cache
	c.mu.Lock()
	defer c.mu.Unlock()
	charge := len(p) + 128
	c.pending -= charge
	key := rowKey(b.meta.ID)
	if commit && c.items[key] == nil {
		c.items[key] = c.lru.PushFront(cached{key, p})
		b.d.c.rowIndexes.Add(1)
	} else {
		c.used -= charge
	}
}

func (b *builder) indexRecord(key string, off uint64, row []byte) {
	if off > math.MaxUint32 || uint64(len(row)) > math.MaxUint32 {
		b.finishDirectory(false)
		return
	}
	p := b.directory
	h := maphash.String(b.d.seed, key)
	n := len(p) / rowSlotBytes
	i := int(uint32(h) % uint32(n))
	for j := 0; j < min(n, probeLimit); j++ {
		slot := p[i*rowSlotBytes:][:rowSlotBytes]
		if order.Uint32(slot[8:]) == 0 {
			order.PutUint32(slot, uint32(h>>32))
			order.PutUint32(slot[4:], uint32(off))
			order.PutUint32(slot[8:], uint32(len(row)))
			order.PutUint32(slot[12:], crc(row))
			return
		}
		i++
		if i == n {
			i = 0
		}
	}
	// All inspected slots are permanently occupied. A future lookup of
	// this key will reach the limit and delegate to the ordinary index.
}

// covered only when the answer from this run is conclusive. A fingerprint
// collision requires full key comparison. Count every data request even on
// a collision followed by an ordinary block search.
func (r *run) readIndex(d *DB, key []byte, h uint64) (v record, covered bool, probes int, err error) {
	p := d.cache.get(rowKey(r.ID))
	if p == nil {
		return
	}
	c := &d.c
	c.rowChecks.Add(1)
	n := len(p) / rowSlotBytes
	i := int(uint32(h) % uint32(n))
	for j := 0; j < min(n, probeLimit); j++ {
		slot := p[i*rowSlotBytes:][:rowSlotBytes]
		size := int(order.Uint32(slot[8:]))
		if size == 0 {
			c.rowSkips.Add(1)
			return record{}, true, probes, nil
		}
		if order.Uint32(slot) == uint32(h>>32) {
			off := uint64(order.Uint32(slot[4:]))
			probes++
			c.pointProbes.Add(1)
			raw, e := (sourceIO{d: d, kind: pointIO}).read(r, false, off, size)
			if e != nil {
				return record{}, false, probes, e
			}
			if crc(raw) != order.Uint32(slot[12:]) {
				return record{}, false, probes, damage("row checksum in run %d at %d", r.ID, off)
			}
			rec, k, tail, e := recordView(raw)
			if e != nil || len(tail) != 0 || rec.seq < r.MinSeq || rec.seq > r.MaxSeq {
				return record{}, false, probes, damage("row address or sequence in run %d", r.ID)
			}
			if bytes.Equal(k, key) {
				c.rowHits.Add(1)
				return rec, true, probes, nil
			}
			c.rowCollisions.Add(1)
		}
		i++
		if i == n {
			i = 0
		}
	}
	c.rowAbstains.Add(1)
	return
}
