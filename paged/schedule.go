package paged

// A live row has one service slot. All times are relative to the current
// query. A completed service is represented by -1 at the next boundary.
import (
	"cmp"
	"container/heap"
	"slices"
)

type job struct {
	key uint64
	at  int64
}

type file struct {
	due  int64
	rows []job
}

type pool struct {
	root *file
	rest []*file
	wake int64
}

type planner struct {
	pools []*pool
	ticks int64
}

func earlier(p, q *pool) bool {
	return p.wake < q.wake || (p.wake == q.wake && p.root.due > q.root.due)
}

func (p *pool) files() []*file {
	return append([]*file{p.root}, p.rest...)
}

func (s *planner) view() []*file {
	var out []*file
	for _, p := range s.pools {
		out = append(out, p.root)
		out = append(out, p.rest...)
	}
	return out
}

// Remove overwritten versions before accepting the new batch. If the
// root disappears, hand its deadline to a survivor. Do not move its slots.
func (s *planner) prune(batch map[uint64]Record) {
	if len(batch) == 0 {
		return
	}
	out := make([]*pool, 0, len(s.pools))
	for _, p := range s.pools {
		cap := p.root.due
		var live []*file
		for _, f := range p.files() {
			drop := 0
			for _, x := range f.rows {
				if _, ok := batch[x.key]; ok {
					drop++
				}
			}
			if drop == len(f.rows) {
				continue
			}
			if drop > 0 {
				kept := make([]job, 0, len(f.rows)-drop)
				for _, x := range f.rows {
					if _, ok := batch[x.key]; !ok {
						kept = append(kept, x)
					}
				}
				f.rows = kept
			}
			live = append(live, f)
		}
		if len(live) != 0 {
			live[0].due = cap
			out = append(out, &pool{live[0], live[1:], p.wake})
		}
	}
	s.pools = out
}

// Tie breaking is deterministic. No input depends on iteration order of a map.
type candidates []*file

func (c candidates) Len() int { return len(c) }
func (c candidates) Less(i, j int) bool {
	if c[i].due != c[j].due {
		return c[i].due < c[j].due
	}
	return c[i].rows[0].key < c[j].rows[0].key
}
func (c candidates) Swap(i, j int) { c[i], c[j] = c[j], c[i] }
func (c *candidates) Push(x any)   { *c = append(*c, x.(*file)) }
func (c *candidates) Pop() any {
	a := *c
	last := a[len(a)-1]
	a[len(a)-1] = nil
	*c = a[:len(a)-1]
	return last
}

// Reissue only rows whose former slot has passed. The fee proof labels
// each issued slot by its issuance time. Execution needs only the new slot.
func refill(rows []job, now, end int64) int64 {
	for i, x := range rows {
		if x.at < now {
			rows[i].at = end
			end++
		}
	}
	return end
}

func (s *planner) arrange(now int64, base *file, rest []*file) {
	outer := s.pools
	slices.SortStableFunc(outer, func(a, b *pool) int { return cmp.Compare(a.root.due, b.root.due) })
	// Earliest wake among each suffix of the not-yet-absorbed pools.
	best := make([]*pool, len(outer)+1)
	for i := len(outer) - 1; i >= 0; i-- {
		p := outer[i]
		if best[i+1] != nil && earlier(best[i+1], p) {
			p = best[i+1]
		}
		best[i] = p
	}
	q := candidates(rest)
	heap.Init(&q)
	used := 0
	gap, cut := base.due, base.due
	var locked []job
	stopAt := int64(-1)
	for {
		for used < len(outer) && outer[used].root.due <= cut {
			p := outer[used]
			heap.Push(&q, p.root)
			for _, f := range p.rest {
				heap.Push(&q, f)
			}
			used++
		}
		p := best[used]
		if stopAt < 0 && len(q) != 0 && q[0].due <= gap && (p == nil || q[0].due <= p.wake) {
			f := heap.Pop(&q).(*file)
			gap -= f.due - now
			cut = refill(f.rows, now, cut)
			locked = append(locked, f.rows...)
			if gap <= f.due {
				stopAt = f.due
			}
			continue
		}
		// Copy the surviving slice so prior backing arrays cannot pin dead rows.
		s.pools = slices.Clone(outer[used:])
		if stopAt < 0 && p != nil && p.wake < gap {
			p.rest = append(p.rest, base)
			if len(locked) > 0 {
				p.rest = append(p.rest, &file{cut, locked})
			}
			p.rest = append(p.rest, q...)
			return
		}
		if len(locked) == 0 {
			if len(q) != 0 {
				panic("unattached files")
			}
			s.pools = append(s.pools, &pool{root: base, wake: base.due})
		} else {
			if stopAt < 0 {
				stopAt = gap
			}
			s.pools = append(s.pools, &pool{&file{cut, locked}, append([]*file{base}, q...), stopAt})
		}
		return
	}
}

func (s *planner) advance(batch map[uint64]Record) int {
	if len(batch) > 0 {
		s.prune(batch)
		b := make([]job, 0, len(batch))
		for key := range batch {
			b = append(b, job{key: key})
		}
		slices.SortFunc(b, func(a, c job) int { return cmp.Compare(a.key, c.key) })
		for i := range b {
			b[i].at = int64(i)
		}
		s.arrange(0, &file{int64(len(b)), b}, nil)
	}
	fired := 0
	prev := int64(-1)
	for len(s.pools) > 0 {
		first := 0
		for i, p := range s.pools {
			if earlier(p, s.pools[first]) {
				first = i
			}
		}
		p := s.pools[first]
		t := p.wake
		if t >= s.ticks {
			break
		}
		if t <= prev {
			panic("non-increasing wake")
		}
		prev = t
		fired++
		s.pools = slices.Delete(s.pools, first, first+1)
		p.root.due = refill(p.root.rows, t, p.root.due)
		if p.root.due <= t {
			panic("empty root")
		}
		s.arrange(t, p.root, p.rest)
	}
	for _, p := range s.pools {
		p.wake -= s.ticks
		for _, f := range p.files() {
			f.due -= s.ticks
			for i := range f.rows {
				f.rows[i].at = max(int64(-1), f.rows[i].at-s.ticks)
			}
		}
	}
	return fired
}
