package kv

import (
	"bytes"
	"container/heap"
	"hash/maphash"
)

func (d *DB) enterRead() error {
	select {
	case <-d.stop:
		return ErrClosed
	case d.readers <- struct{}{}:
	}
	d.mu.RLock()
	if err := d.status(); err != nil {
		d.exitRead()
		return err
	}
	return nil
}
func (d *DB) exitRead() { d.mu.RUnlock(); <-d.readers }

func (r *run) lookup(src sourceIO, key []byte) (record, error) {
	ic := indexCursor{r: r, src: src}
	i, err := ic.lowerBound(key)
	if err != nil {
		return record{}, err
	}
	if i == r.Blocks {
		return record{}, nil
	}
	ref, err := ic.at(i)
	if err != nil {
		return record{}, err
	}
	b, err := ic.load(ref)
	if err != nil {
		return record{}, err
	}
	idx, err := b.lowerBound(key)
	if err != nil {
		return record{}, err
	}
	if idx == b.count {
		return record{}, damage("separator too large in run %d", r.ID)
	}
	v, err := b.at(idx)
	if err != nil {
		return record{}, err
	}
	if v.key != string(key) {
		return record{}, nil
	}
	if v.seq < r.MinSeq || v.seq > r.MaxSeq {
		return record{}, damage("sequence in run %d", r.ID)
	}
	return v, nil
}

// Get returns a caller-owned byte slice. A tombstone or expired latest version
// terminates the search even when an older run still has a live value.
func (d *DB) Get(key []byte) ([]byte, error) {
	if err := d.enterRead(); err != nil {
		return nil, err
	}
	defer d.exitRead()
	var probes int
	defer func() { d.pointTick(probes) }()
	d.c.gets.Add(1)
	now := d.opts.Clock().UnixNano()
	var best record
	if node, ok := d.mem[string(key)]; ok {
		best = node.row
	} else if hint, ok := d.heads.current[string(key)]; ok {
		probes++
		d.c.headReads.Add(1)
		v, err := hint.fetch(d, key)
		if err != nil {
			return nil, err
		}
		best = v
	} else {
		src := sourceIO{d: d, kind: pointIO}
		var hash uint64
		if d.opts.FilterBitsPerKey > 0 || d.opts.RowIndex {
			hash = maphash.Bytes(d.seed, key)
		}
		for i := len(d.runs) - 1; i >= 0; i-- {
			r := d.runs[i]
			if r.MaxSeq <= best.seq || bytes.Compare(key, r.Lo) < 0 || bytes.Compare(key, r.Hi) > 0 {
				continue
			}
			if d.opts.RowIndex {
				hit, covered, n, err := r.readIndex(d, key, hash)
				probes += n
				if err != nil {
					return nil, err
				}
				if covered {
					if hit.seq > best.seq {
						best = hit
					}
					continue
				}
			}
			if d.opts.FilterBitsPerKey > 0 && d.rejects(r.ID, hash) {
				continue
			}
			probes++
			d.c.pointProbes.Add(1)
			v, err := r.lookup(src, key)
			if err != nil {
				return nil, err
			}
			if v.seq > best.seq {
				best = v
			}
		}
	}
	if best.seq == 0 || best.invisible(now) {
		return nil, ErrNotFound
	}
	return bytes.Clone(best.val), nil
}

type iterator struct {
	ic                                     indexCursor
	mem                                    memCursor
	page                                   dataBlock
	pos                                    int
	nextBlock                              uint64
	current                                record
	start, end                             []byte
	full                                   bool
	rows, seenMin, seenMax, expectedOffset uint64
}

func diskIterator(src sourceIO, r *run, start, end []byte) (*iterator, error) {
	it := &iterator{ic: indexCursor{src: src, r: r}, start: start, end: end, full: start == nil && end == nil}
	if start != nil {
		idx, err := it.ic.lowerBound(start)
		if err != nil {
			return nil, err
		}
		it.nextBlock = idx
	}
	return it, nil
}
func (it *iterator) advance() (bool, error) {
	r := it.ic.r
	if r == nil {
		var ok bool
		it.current, ok = it.mem.next()
		return ok, nil
	}
	for it.pos == it.page.count {
		if it.nextBlock >= r.Blocks {
			if it.full && (it.expectedOffset != r.DataBytes || it.rows != r.Records ||
				it.current.key != string(r.Hi) || it.seenMin != r.MinSeq || it.seenMax != r.MaxSeq) {
				return false, damage("descriptor mismatch in run %d", r.ID)
			}
			return false, nil
		}
		ref, err := it.ic.at(it.nextBlock)
		if err != nil {
			return false, err
		}
		if it.full && ref.off != it.expectedOffset {
			return false, damage("run %d block gap", r.ID)
		}
		it.expectedOffset = ref.off + uint64(ref.n)
		it.nextBlock++
		it.page, err = it.ic.load(ref)
		if err != nil {
			return false, err
		}
		it.pos = 0
		if it.start != nil {
			it.pos, err = it.page.lowerBound(it.start)
			if err != nil {
				return false, err
			}
			it.start = nil
		}
	}
	row, err := it.page.at(it.pos)
	if err != nil {
		return false, err
	}
	it.pos++
	if it.end != nil && row.key >= string(it.end) {
		return false, nil
	}
	if row.seq < r.MinSeq || row.seq > r.MaxSeq || (it.rows > 0 && row.key <= it.current.key) {
		return false, damage("unordered or out-of-range record in run %d", r.ID)
	}
	if it.rows == 0 {
		if it.full && row.key != string(r.Lo) {
			return false, damage("run %d minimum key", r.ID)
		}
		it.seenMin = row.seq
	}
	it.seenMin = min(it.seenMin, row.seq)
	it.seenMax = max(it.seenMax, row.seq)
	it.rows++
	it.current = row
	return true, nil
}

type frontier []*iterator

func (h frontier) Len() int { return len(h) }
func (h frontier) Less(i, j int) bool {
	x, y := h[i].current, h[j].current
	if x.key == y.key {
		return x.seq > y.seq
	}
	return x.key < y.key
}
func (h frontier) Swap(i, j int) { h[i], h[j] = h[j], h[i] }
func (h *frontier) Push(x any)   { *h = append(*h, x.(*iterator)) }
func (h *frontier) Pop() any {
	n := len(*h) - 1
	last := (*h)[n]
	(*h)[n] = nil
	*h = (*h)[:n]
	return last
}

func walk(inputs []*iterator, visit func(record) (bool, error)) error {
	h := make(frontier, 0, len(inputs))
	for _, it := range inputs {
		ok, err := it.advance()
		if err != nil {
			return err
		}
		if ok {
			h = append(h, it)
		}
	}
	heap.Init(&h)
	for len(h) > 0 {
		winner := h[0].current
		more, err := visit(winner)
		if err != nil || !more {
			return err
		}
		for len(h) > 0 && h[0].current.key == winner.key {
			ok, err := h[0].advance()
			if err != nil {
				return err
			}
			if ok {
				heap.Fix(&h, 0)
			} else {
				heap.Pop(&h)
			}
		}
	}
	return nil
}

// Scan visits [start,end) in unsigned lexicographic byte order. A nil end
// has no upper bound. The visitor gets owned copies and returns false to end
// early. It runs under a read lock and must not call methods on the same DB.
func (d *DB) Scan(start, end []byte, visit func(key, value []byte) bool) error {
	if visit == nil {
		return ErrInvalid
	}
	if err := d.enterRead(); err != nil {
		return err
	}
	defer d.exitRead()
	defer d.tick()
	d.c.scans.Add(1)
	if end != nil && bytes.Compare(start, end) >= 0 {
		return nil
	}
	now := d.opts.Clock().UnixNano()
	sources := make([]*iterator, 0, len(d.runs)+1)
	if len(d.mem) > 0 {
		sources = append(sources, &iterator{mem: seek(d.root, start, end)})
	}
	for _, r := range d.runs {
		if bytes.Compare(start, r.Hi) > 0 || (end != nil && bytes.Compare(end, r.Lo) <= 0) {
			continue
		}
		it, err := diskIterator(sourceIO{d: d, kind: scanIO}, r, start, end)
		if err != nil {
			return err
		}
		sources = append(sources, it)
	}
	return walk(sources, func(r record) (bool, error) {
		select {
		case <-d.stop:
			return false, ErrClosed
		default:
		}
		if r.invisible(now) {
			return true, nil
		}
		return visit([]byte(r.key), bytes.Clone(r.val)), nil
	})
}

// Prefix has the same visitor contract as Scan. All-0xff and empty prefixes
// have no finite upper bound.
func (d *DB) Prefix(prefix []byte, visit func(key, value []byte) bool) error {
	upper := bytes.Clone(prefix)
	for i := len(upper) - 1; i >= 0; i-- {
		if upper[i] != 255 {
			upper[i]++
			return d.Scan(prefix, upper[:i+1], visit)
		}
	}
	return d.Scan(prefix, nil, visit)
}

func (d *DB) verifyRuns() error {
	for _, r := range d.runs {
		it, err := diskIterator(sourceIO{d: d, kind: verifyIO}, r, nil, nil)
		if err != nil {
			return err
		}
		for {
			ok, e := it.advance()
			if e != nil {
				return e
			}
			if !ok {
				break
			}
		}
	}
	return nil
}

// Verify reads every live index entry and data block, bypassing caches.
// Open separately checks the current manifest and WAL frames.
func (d *DB) Verify() error {
	if err := d.enterRead(); err != nil {
		return err
	}
	defer d.exitRead()
	return d.verifyRuns()
}
