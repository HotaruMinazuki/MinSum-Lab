package kv

import "sort"

// A committed run reports its measured encoded size. We only lower the
// nominal estimate for released material, never for the inherited base.
// In the absence of reductions this is exactly the fixed-weight controller.
// A partial release can be charged more than its share after deduplication.
// No perfect live-key oracle and no on-disk split are assumed here.
func releaseEstimate(f plannedRun, part uint64, price map[uint64]uint64) uint64 {
	var actual uint64
	for _, id := range f.ids {
		actual += price[id]
	}
	return min(part, actual)
}

// Implements research/FIVE_WHOLE.md. The only number needed to distinguish
// the head's two logical parts is the base price. The whole list of IDs goes
// into the result, including mandatory inherited material, in both cases.
func (p *deadlinePlan) activateWhole(t, fresh uint64, price map[uint64]uint64) {
	var ids []uint64
	var ready, inherited uint64
	start := t
	order := uint64(noDeadline)
	if fresh != 0 {
		order = fresh
		ready = price[fresh]
		ids = append(ids, fresh)
	}
	var candidates []plannedRun
	keep := p.pools[:0]
	for _, pool := range p.pools {
		if pool.wake > t {
			keep = append(keep, pool)
			continue
		}
		head := pool.pieces[0]
		order = min(order, head.serial)
		start = max(start, pool.end)
		n := head.nominal
		if pool.end > t {
			n -= pool.base
			inherited += pool.base
		}
		ready += releaseEstimate(head, n, price)
		ids = append(ids, head.ids...)
		k := 1
		for k < len(pool.pieces) && pool.pieces[k].end <= t {
			x := pool.pieces[k]
			order = min(order, x.serial)
			ids = append(ids, x.ids...)
			ready += releaseEstimate(x, x.nominal, price)
			k++
		}
		candidates = append(candidates, pool.pieces[k:]...)
	}
	g := inherited + ready
	if g == 0 {
		panic("whole deadline: empty activation")
	}
	end := start + 4*ready
	remaining := keep[:0]
	for _, pool := range keep {
		if pool.end <= end {
			candidates = append(candidates, pool.pieces...)
		} else {
			remaining = append(remaining, pool)
		}
	}
	clear(p.pools[len(remaining):])
	p.pools = remaining
	// Immutable trace ID orders ties. The proof allows any fixed tie rule.
	sort.Slice(candidates, func(i, j int) bool {
		a, b := candidates[i], candidates[j]
		if a.end == b.end {
			return a.serial < b.serial
		}
		return a.end < b.end
	})
	var used uint64
	k := 0
	for k < len(candidates) && used+candidates[k].nominal < g {
		used += candidates[k].nominal
		order = min(order, candidates[k].serial)
		ids = append(ids, candidates[k].ids...)
		k++
	}
	p.serial++
	p.turns++
	head := plannedRun{ids, g + used, end, order}
	q := deadlinePool{base: g, end: end, wake: end, duration: end - t}
	q.pieces = append([]plannedRun{head}, candidates[k:]...)
	if k < len(candidates) {
		q.wake = candidates[k].end
	}
	p.pools = append(p.pools, q)
}
