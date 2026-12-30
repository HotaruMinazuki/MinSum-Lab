package kv

// Deadline adapts the two whole-file algorithms in research/.
// A file is priced in ceil(bytes/BytesPerUnit) blocks.
// Only callbacks from a single DB should use the same instance. Scheduling is
// volatile. Visibility and durability never depend on the scheduling state.
import (
	"sort"
	"sync/atomic"
)

// Deadline keeps just the active file identities. A virtual piece may refer
// to several physical files while the one background worker is catching up.
type Deadline struct {
	BytesPerUnit uint64
	// CarryBase uses the 5-competitive mathematical schedule before adding
	// the engineering caps. If false use POOL.md, h=3/4 and l=1.
	CarryBase bool
	// InputBytesLimit limits one choice of physical input files. 0 disables it.
	InputBytesLimit uint64
	// MinMergeBytes is an optional lower limit for an ordinary compaction.
	// The MaxRuns safety valve of DB is independent of this setting.
	MinMergeBytes uint64

	next      atomic.Uint64
	plan      deadlinePlan
	price     map[uint64]uint64
	processed uint64
	// These fields are not sampled from the foreground path.
	calls, batches, actions, resets, skips atomic.Uint64
}

type DeadlineStats struct {
	Decisions, FlushInputs, Activations, Resets, TurnsSkipped uint64
}

func (a *Deadline) Stats() DeadlineStats {
	return DeadlineStats{a.calls.Load(), a.batches.Load(), a.actions.Load(), a.resets.Load(), a.skips.Load()}
}

type plannedRun struct {
	ids                  []uint64
	nominal, end, serial uint64
}
type deadlinePool struct {
	end, duration, wake uint64
	pieces              []plannedRun // With carry, the first piece is the head.
	base                uint64
}
type deadlinePlan struct {
	serial, turns, skipped uint64
	pools                  []deadlinePool
	carry                  bool
}

const noDeadline = ^uint64(0)

func (a *Deadline) units(n uint64) uint64 {
	unit := a.BytesPerUnit
	if unit == 0 {
		unit = 32 << 10
	}
	if n == 0 {
		return 1
	}
	return (n-1)/unit + 1
}

func (p *deadlinePlan) first() uint64 {
	due := uint64(noDeadline)
	for i := range p.pools {
		due = min(due, p.pools[i].wake)
	}
	return due
}

// Quantities are integral quarter ticks. 3*M+4*w is the lifetime and
// 3*sum >= lifetime is the exact guard. No rounded real-time comparisons.
func (p *deadlinePlan) activate(t uint64, fresh uint64, price map[uint64]uint64) {
	if p.carry {
		p.activateWhole(t, fresh, price)
		return
	}
	var set []uint64
	var old, current uint64
	if fresh != 0 {
		set = append(set, fresh)
		current = price[fresh]
	}
	for i := range p.pools {
		q := &p.pools[i]
		if q.wake > t {
			continue
		}
		k := 0
		for k < len(q.pieces) && q.pieces[k].end <= t {
			run := q.pieces[k]
			old += run.nominal
			for _, id := range run.ids {
				current += price[id]
			}
			set = append(set, run.ids...)
			k++
		}
		q.pieces = q.pieces[k:] // any remaining part is taken over below
	}
	if current == 0 {
		panic("deadline: no input at scheduled activation")
	}
	p.turns++
	p.serial++
	d := 3*old + 4*current
	q := deadlinePool{end: t + d, duration: d, wake: t + d}
	q.pieces = append(q.pieces, plannedRun{set, current, q.end, p.serial})
	keep := p.pools[:0]
	for _, prior := range p.pools {
		if prior.end <= q.end {
			q.pieces = append(q.pieces, prior.pieces...)
		} else {
			keep = append(keep, prior)
		}
	}
	clear(p.pools[len(keep):])
	p.pools = keep
	if len(q.pieces) > 1 {
		sort.Slice(q.pieces, func(i, j int) bool {
			x, y := q.pieces[i], q.pieces[j]
			if x.end == y.end {
				return x.serial < y.serial
			}
			return x.end < y.end
		})
		k := 0
		var sum uint64
		for k < len(q.pieces) {
			x := q.pieces[k]
			if 3*(sum+x.nominal) >= d {
				q.wake = x.end
				break
			}
			k++
			sum += x.nominal
		}
		// A new immediately triggered pool skips preassembly.
		if q.wake > t && k >= 2 {
			var ids []uint64
			for _, part := range q.pieces[:k] {
				ids = append(ids, part.ids...)
			}
			p.serial++
			merged := plannedRun{ids, sum, q.pieces[k-1].end, p.serial}
			q.pieces = append([]plannedRun{merged}, q.pieces[k:]...)
		}
	}
	p.pools = append(p.pools, q)
}

// Advance on a half-open interval. A lone run can renew unchanged many
// times. Only skip cycles whose *next* deadline is strictly before every
// other possible event. This preserves ties, takeovers and input boundaries.
func (p *deadlinePlan) advance(limit uint64, price map[uint64]uint64) {
	for {
		due := p.first()
		if due >= limit {
			return
		}
		for i := range p.pools {
			q := &p.pools[i]
			if q.wake != due || len(q.pieces) != 1 {
				continue
			}
			barrier := limit
			for j := range p.pools {
				if i != j {
					barrier = min(barrier, p.pools[j].wake)
				}
			}
			if barrier <= due {
				break
			}
			piece := &q.pieces[0]
			var w uint64
			for _, id := range piece.ids {
				w += price[id]
			}
			if w != piece.nominal || w == 0 {
				break
			}
			period := 7 * w
			if p.carry {
				period = 4 * w
			}
			count := (barrier - 1 - due) / period
			if count > 0 {
				if p.carry {
					q.base = w
				}
				q.duration = period
				q.end = due + count*period
				q.wake = q.end
				piece.end = q.end
				p.serial += count
				if !p.carry {
					piece.serial = p.serial
				}
				p.skipped += count
				due = q.end
			}
			break
		}
		p.activate(due, 0, price)
	}
}

func (a *Deadline) discardPlan() {
	a.processed = 0
	a.plan = deadlinePlan{}
	a.price = nil
	a.next.Store(0)
	a.resets.Add(1)
}

func (a *Deadline) wants(tick uint64) bool { return tick >= a.next.Load() }

func (a *Deadline) Pick(s Snapshot) []uint64 {
	a.calls.Add(1)
	// Bound all clock products and sums. Open DB snapshots contain at most
	// 256 files. Larger synthetic snapshots fall back to the byte policy.
	if s.Ticks >= 1<<58 || len(s.Runs) > maxRunCount || s.MaxMergeRuns < 2 {
		a.discardPlan()
		return AdaptiveBinary{a.BytesPerUnit}.Pick(s)
	}
	if a.processed > s.Ticks {
		a.discardPlan()
	}
	present := make(map[uint64]RunInfo, len(s.Runs))
	for _, r := range s.Runs {
		if r.ID == 0 || a.units(r.Bytes()) >= 1<<44 {
			a.discardPlan()
			return AdaptiveBinary{a.BytesPerUnit}.Pick(s)
		}
		present[r.ID] = r
	}
	for id := range a.price {
		if _, ok := present[id]; !ok {
			a.discardPlan()
			break
		}
	}
	if a.price == nil {
		a.price = make(map[uint64]uint64)
	}
	a.plan.carry = a.CarryBase
	base := a.processed
	end := s.Ticks * 4
	start := a.plan.turns
	skips := a.plan.skipped
	for _, r := range s.Runs {
		if _, ok := a.price[r.ID]; ok {
			continue
		}
		// Publication can race a reader tick. Recovered runs can even have
		// timestamps from another session. Never insert into simulated past.
		when := max(uint64(1), r.CreatedTick) - 1
		if when >= s.Ticks && s.Ticks > 0 {
			when = s.Ticks - 1
		}
		if s.Ticks == 0 {
			when = 0
		}
		when = max(base, when)
		a.plan.advance(4*when, a.price)
		a.price[r.ID] = a.units(r.Bytes())
		a.plan.activate(4*when, r.ID, a.price)
		base = when
		a.batches.Add(1)
	}
	a.plan.advance(end, a.price)
	a.processed = s.Ticks
	a.actions.Add(a.plan.turns - start)
	a.skips.Add(a.plan.skipped - skips)
	// If there is one run, no future read can cause a physical merge.
	// Its scheduling clock is advanced lazily at the next flush.
	if len(s.Runs) <= 1 {
		a.next.Store(noDeadline)
		return nil
	}
	if t := a.plan.first(); t != noDeadline {
		a.next.Store(t/4 + 1)
	} else {
		a.next.Store(noDeadline)
	}

	// Honor fan-in and byte caps, taking the smallest physical runs first.
	// Choose the candidate retiring the most files; never join unrelated pieces.
	var best []uint64
	var bestBytes uint64
	for i := range a.plan.pools {
		for _, part := range a.plan.pools[i].pieces {
			if len(part.ids) < 2 {
				continue
			}
			ids := append([]uint64(nil), part.ids...)
			sort.Slice(ids, func(i, j int) bool {
				x, y := present[ids[i]], present[ids[j]]
				if x.Bytes() == y.Bytes() {
					return x.ID < y.ID
				}
				return x.Bytes() < y.Bytes()
			})
			var total uint64
			k := 0
			for _, id := range ids {
				n := present[id].Bytes()
				if k == s.MaxMergeRuns || (a.InputBytesLimit > 0 && n > a.InputBytesLimit-total) {
					break
				}
				total += n
				k++
			}
			if k >= 2 && total >= a.MinMergeBytes && (k > len(best) || (k == len(best) && total < bestBytes)) {
				best = ids[:k]
				bestBytes = total
			}
		}
	}
	if len(best) > 0 {
		a.next.Store(0)
	}
	return best
}

// applied is called after an atomic manifest publication under the sole
// maintenance token. A manual/forced merge across planned groups invalidates
// only the volatile plan, never the physical index or visibility order.
func (a *Deadline) applied(selected map[uint64]bool, output RunInfo) {
	if output.ID == 0 || a.units(output.Bytes()) >= 1<<44 {
		a.discardPlan()
		return
	}
	for i := range a.plan.pools {
		for j := range a.plan.pools[i].pieces {
			x := &a.plan.pools[i].pieces[j]
			k := 0
			for _, id := range x.ids {
				if selected[id] {
					k++
				}
			}
			if k == 0 {
				continue
			}
			if k != len(selected) {
				a.discardPlan()
				return
			}
			ids := x.ids[:0]
			for _, id := range x.ids {
				if selected[id] {
					delete(a.price, id)
				} else {
					ids = append(ids, id)
				}
			}
			x.ids = append(ids, output.ID)
			a.price[output.ID] = a.units(output.Bytes())
			a.next.Store(0)
			return
		}
	}
	a.discardPlan()
}
