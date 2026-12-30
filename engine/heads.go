package kv

import "hash/maphash"

// A flush contains the newest versions of its keys, including all markers.
// Track a complete flush or none of it. Every key that a newer flush covers
// ceases to count for its previous file even if the new file is too large to
// track. No merge or eviction resurrects an older location. A miss implies
// nothing and Get follows the ordinary sequence-number search.
//
// The directory and all counters below are guarded by DB.mu. The reader
// counter is separately atomic because multiple readers can hold RLock.
type rowPosition struct{ page, slot uint32 }
type headLocation struct {
	owner *headWatch
	pos   rowPosition
	seq   uint64
}
type headWatch struct {
	file              *run
	keys              []string
	remaining, charge int
}
type headDirectory struct {
	current                                  map[string]headLocation
	watch                                    map[*run]*headWatch
	used, peak                               int
	admitted, skipped, evicted, deferred     uint64
	reclaimed, reclaimedBytes, reclaimedRows uint64
}

// The directory accelerates navigation only. Data and index CRCs are still
// checked. A hit must identify the exact sequence that was flushed.
func (h headLocation) fetch(d *DB, key []byte) (record, error) {
	r := h.owner.file
	if d.opts.RowIndex {
		row, ok, _, err := r.readIndex(d, key, maphash.Bytes(d.seed, key))
		if err != nil {
			return record{}, err
		}
		if ok {
			if row.seq != h.seq {
				return record{}, damage("directory mismatch for run %d", r.ID)
			}
			return row, nil
		}
	}
	d.c.pointProbes.Add(1)
	ic := indexCursor{r: r, src: sourceIO{d: d, kind: pointIO}}
	ref, err := ic.at(uint64(h.pos.page))
	if err != nil {
		return record{}, err
	}
	page, err := ic.load(ref)
	if err != nil {
		return record{}, err
	}
	rec, err := page.at(int(h.pos.slot))
	if err != nil {
		return record{}, err
	}
	if rec.seq != h.seq || rec.key != string(key) {
		return record{}, damage("stale location or sequence in run %d", r.ID)
	}
	return rec, nil
}

func (h *headDirectory) forget(r *run) {
	w := h.watch[r]
	if w == nil {
		return
	}
	if w.remaining != 0 {
		for _, key := range w.keys {
			if h.current[key].owner == w {
				delete(h.current, key)
			}
		}
	}
	h.used -= w.charge
	delete(h.watch, r)
}

// Admission includes reverse links and the original key bytes. Like the
// memtable and LRU, this is an accounting limit, not a heap allocator cap.
const headFileCharge = 256
const headKeyCharge = 160

// Called with writer and mu held after a successful immutable file build.
// DB.publish makes all removals and the replacement visible in one manifest.
// If publication fails, the DB is poisoned before releasing mu, and reopening
// discards the entire ephemeral directory. No old data file is unlinked here.
func (d *DB) stageFlush(out *run, canRetire bool) (next, retired []*run) {
	next = make([]*run, 0, len(d.runs)+1)
	limit := d.opts.HeadBytes
	if limit == 0 {
		return append(append(next, d.runs...), out), nil
	}
	h := &d.heads
	charge := headFileCharge + len(d.mem)*headKeyCharge
	for key := range d.mem {
		charge += len(key)
		if old := h.current[key].owner; old != nil {
			old.remaining--
			delete(h.current, key)
		}
	}
	for _, r := range d.runs {
		if w := h.watch[r]; w != nil && w.remaining == 0 {
			if canRetire {
				h.forget(r)
				retired = append(retired, r)
				continue
			}
			if d.opts.RetireStale {
				h.deferred++
			} else {
				h.forget(r)
			}
		}
		next = append(next, r)
	}
	if charge > limit {
		h.skipped++
		return append(next, out), retired
	}
	// Oldest first. Forget only volatile proofs, never partially counted
	// keys. Eviction therefore cannot turn a partial flush into a proof.
	for _, r := range next {
		if h.used+charge <= limit {
			break
		}
		if h.watch[r] != nil {
			h.forget(r)
			h.evicted++
		}
	}
	if h.current == nil {
		h.current = make(map[string]headLocation, len(d.mem))
		h.watch = make(map[*run]*headWatch)
	}
	w := &headWatch{file: out, keys: make([]string, 0, len(d.mem)), remaining: len(d.mem), charge: charge}
	h.watch[out] = w
	for key, node := range d.mem {
		w.keys = append(w.keys, key)
		h.current[key] = headLocation{w, node.pos, node.row.seq}
	}
	h.admitted++
	h.used += charge
	h.peak = max(h.peak, h.used)
	return append(next, out), retired
}

func (d *DB) retireRun(r *run) {
	d.cleanupError(r.close())
	d.remove(runName(r.ID, "sst"))
	d.remove(runName(r.ID, "idx"))
}
