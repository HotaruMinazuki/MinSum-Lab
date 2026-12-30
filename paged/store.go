package paged

import (
	"errors"
	"math"
	"os"
)

var errClosed = errors.New("paged store closed")

// Step applies the batch (last operation per key wins) and then makes one
// point query, even for an empty batch. A tombstone persists as a head.
// Any operational failure poisons this scratch store. Only Close is then
// useful. Counters on a failed store may include partial I/O.
func (s *Store) Step(input []Record, key uint64) (Record, bool, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.poison != nil {
		return Record{}, false, s.poison
	}
	batch := make(map[uint64]Record)
	for _, x := range input {
		batch[x.Key] = x
	}
	if err := s.transition(batch); err != nil {
		s.poison = err
		return Record{}, false, err
	}
	r, ok, err := s.lookup(key)
	s.poison = err
	return r, ok, err
}

// No deadline grows by more than the current population per arrangement.
// Guard the finite implementation separately from the unbounded theorem.
func (s *Store) fits(n int) bool {
	upper := uint64(len(s.index)) + uint64(n)
	if upper > uint64(math.MaxInt64/PageBytes) {
		return false
	}
	room := math.MaxInt64 - int64(upper)*(s.plan.ticks+1) - s.plan.ticks
	for _, p := range s.plan.pools {
		if p.root.due > room {
			return false
		}
	}
	margin := math.MaxUint64 - uint64(s.plan.ticks) - upper - 1
	c := s.stats
	if max(c.Queries, c.Fresh, c.Wakes, c.Cleanings, c.Born, s.serial) > margin {
		return false
	}
	// A step scans at most the old pages and outputs/probes at most upper.
	return math.MaxUint64-c.Cost() >= c.Pages+2*upper
}

func (s *Store) transition(batch map[uint64]Record) error {
	if !s.fits(len(batch)) {
		return errors.New("paged counter or clock limit")
	}
	s.stats.Queries++
	if len(batch) > 0 {
		s.stats.Batches++
	}
	s.stats.Fresh += uint64(len(batch))
	replaced := 0
	for k := range batch {
		if s.index[k] != nil {
			replaced++
		}
	}
	s.stats.Replaced += uint64(replaced)
	s.stats.Wakes += uint64(s.plan.advance(batch))

	next := make(map[uint64]*run)
	claimed := make(map[*run]*file)
	keep := make(map[*run]bool)
	var files []*run
	var total, jobs, staged uint64
	for _, g := range s.plan.view() {
		var input []Record
		var sources []*run
		jobs += uint64(len(g.rows))
		for _, x := range g.rows {
			if v, ok := batch[x.key]; ok {
				input = append(input, v)
				continue
			}
			old := s.index[x.key]
			if old == nil {
				return errors.New("missing source")
			}
			if other := claimed[old]; other != nil {
				if other != g {
					return errors.New("split source")
				}
			} else {
				claimed[old] = g
				sources = append(sources, old)
			}
		}
		reuse := len(input) == 0 && len(sources) == 1
		clean := reuse && s.compact && len(sources[0].last) > 4*pages(len(g.rows))
		var output *run
		if reuse && !clean {
			output = sources[0]
			keep[output] = true
			for _, x := range g.rows {
				next[x.key] = output
			}
		} else {
			var err error
			output, err = s.writeRun(sources, input, batch, g, next)
			if err != nil {
				return err
			}
			staged += uint64(len(output.last))
			if clean {
				s.stats.Extra += uint64(len(output.last))
				s.stats.Cleanings++
			} else {
				s.stats.Born++
			}
		}
		files = append(files, output)
		total += uint64(len(output.last))
	}
	if len(next) != len(s.index)+len(batch)-replaced || uint64(len(next)) != jobs {
		return errors.New("head count mismatch")
	}
	s.stats.PeakPages = max(s.stats.PeakPages, s.stats.Pages+staged)
	for _, f := range s.files {
		if !keep[f] {
			if err := os.Remove(f.path); err != nil {
				return err
			}
			delete(s.owned, f.path)
		}
	}
	s.index, s.files = next, files
	s.stats.Live = uint64(len(next))
	s.stats.Jobs = jobs
	s.stats.Files = uint64(len(files))
	s.stats.Pages = total
	return nil
}

// Close removes only files created by this store and its empty
// subdirectory. It does not recursively remove unrelated paths.
func (s *Store) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.poison = errClosed
	if s.dir == "" {
		return nil
	}
	for name := range s.owned {
		if err := os.Remove(name); err != nil && !errors.Is(err, os.ErrNotExist) {
			return err
		}
		delete(s.owned, name)
	}
	if err := os.Remove(s.dir); err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	s.dir = ""
	s.files = nil
	s.index = nil
	s.plan.pools = nil
	return nil
}
