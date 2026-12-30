package kv

// A merge has the exclusive maintenance token. A newer flush named by
// the directory is already in the published manifest. It is not a source,
// and Flush cannot retire any run until this merge releases the token.
// In particular the witness remains durable even if yet another Flush
// evicts it from the volatile directory between this test and publication.
// A missing hint (or a busy lock) always falls back to copying the winner.
// No decision is made using an unflushed write, including a durable WAL.
func (d *DB) obsolete(r record, selected map[uint64]bool) bool {
	if !d.mu.TryRLock() {
		d.c.shadowLockMisses.Add(1)
		return false
	}
	loc, ok := d.heads.current[r.key]
	skip := ok && loc.seq > r.seq && !selected[loc.owner.file.ID]
	d.mu.RUnlock()
	return skip
}

// Both optional scheduling hints are volatile. Every file participates
// in lookups, integrity checks and manual or pressure-driven merges.
// A policy receives a private list with zero, one or two runs held back.
type churnWindow struct {
	recent, base, left, spent    uint64
	recentHolds, holds, releases uint64
}

func (w *churnWindow) releaseBase() {
	w.spent = w.base
	w.base = 0
	w.left = 0
	w.releases++
}

func (w *churnWindow) merged(selected map[uint64]bool) {
	if selected[w.recent] {
		w.recent = 0
	}
	if selected[w.base] {
		w.releaseBase()
	}
}

func (w *churnWindow) filter(s *Snapshot) {
	if w.recent == 0 && w.base == 0 {
		return
	}
	runs := s.Runs[:0]
	for _, r := range s.Runs {
		if r.ID != w.recent && r.ID != w.base {
			runs = append(runs, r)
		}
	}
	s.Runs = runs
}

// Called under writer and mu while preparing a flush. Failed publication
// poisons the DB, so no policy can act on a failed transition. A hot flush
// overwrites at least half the operations in its own WAL interval. A cold
// base must be at least twice as large as that flush, and is released after
// one base volume of new immutable bytes (including this flush), or on
// transition out of the hot phase. Do not renew the same expired base.
func (d *DB) onFlush(next []*run, out *run) {
	if !d.opts.HoldRecent && !d.opts.ProtectBase {
		return
	}
	w := &d.churn
	hot := d.seq-d.durableSeq >= 2*out.Records
	w.recent = 0
	if d.opts.HoldRecent && hot && d.heads.watch[out] != nil {
		w.recent = out.ID
		w.recentHolds++
	}
	if !d.opts.ProtectBase {
		return
	}
	var biggest *run
	present := false
	for _, r := range next {
		if r.ID == w.base {
			present = true
		}
		if r != out && (biggest == nil || r.Bytes() > biggest.Bytes()) {
			biggest = r
		}
	}
	if w.base != 0 && (!hot || !present) {
		w.releaseBase()
	}
	if !hot {
		// A cold phase permits a new protection window on a later burst.
		w.spent = 0
		return
	}
	if w.base == 0 && biggest != nil && biggest.ID != w.spent && biggest.Bytes()/2 >= out.Bytes() {
		w.base = biggest.ID
		w.left = biggest.Bytes()
		w.holds++
	}
	if w.base != 0 {
		if out.Bytes() >= w.left {
			w.releaseBase()
		} else {
			w.left -= out.Bytes()
		}
	}
}
