package paged

import (
	"bytes"
	"encoding/json"
	"math/rand"
	"os"
	"slices"
	"testing"
)

type costs struct {
	Compact                        bool
	WorstPrefix                    int
	AtWorst, AtWorstOpt, Cost, Opt uint64
	Stats                          Stats
}

// The offline solver runs in Python. Only the test harness has access to
// its answers. The storage API sees just the present records and one key.
func TestOracle(t *testing.T) {
	var check struct {
		Weights []int
		Masks   []int
		Optimum []uint64
	}
	raw, err := os.ReadFile("oracle.json")
	if err != nil {
		t.Fatal(err)
	}
	if err = json.Unmarshal(raw, &check); err != nil {
		t.Fatal(err)
	}
	if len(check.Masks) != 1024 || len(check.Masks) != len(check.Optimum) || len(check.Weights) != 6 {
		t.Fatal("oracle shape")
	}
	var results []costs
	for _, compact := range []bool{false, true} {
		run, err := New(t.TempDir(), compact)
		if err != nil {
			t.Fatal(err)
		}
		out := costs{Compact: compact, AtWorstOpt: 1}
		expected := map[uint64]Record{}
		for i, mask := range check.Masks {
			start := uint64(0)
			var data []Record
			for j, n := range check.Weights {
				if mask&(1<<j) != 0 {
					for k := start; k < start+uint64(n*Slots); k++ {
						v := rec(k, i, (i+j)%11 == 0)
						data = append(data, v)
						expected[k] = v
					}
				}
				start += uint64(n * Slots)
			}
			key := uint64(i*761) % (start + 23)
			got, ok, e := run.Step(data, key)
			v, present := expected[key]
			if e != nil || ok != (present && !v.Delete) || ok && v != got {
				t.Fatalf("bad oracle query %d %v", i, e)
			}
			auditPlan(t, &run.plan, expected)
			a, b := run.Stats().Cost(), check.Optimum[i]
			if a < b || (!compact && a > 7*b) || (compact && 3*a > 23*b) {
				t.Fatalf("prefix %d: %d vs %d", i+1, a, b)
			}
			if a*out.AtWorstOpt > b*out.AtWorst {
				out.WorstPrefix = i + 1
				out.AtWorst = a
				out.AtWorstOpt = b
			}
			out.Cost = a
			out.Opt = b
		}
		out.Stats = run.Stats()
		results = append(results, out)
		if err = run.Close(); err != nil {
			t.Fatal(err)
		}
	}
	data, err := json.MarshalIndent(results, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	data = append(data, '\n')
	if os.Getenv("PAGED_REGENERATE") == "1" {
		if err = os.WriteFile("comparison.json", data, 0644); err != nil {
			t.Fatal(err)
		}
	}
	ref, err := os.ReadFile("comparison.json")
	if err != nil || !bytes.Equal(bytes.ReplaceAll(ref, []byte("\r\n"), []byte("\n")), data) {
		t.Fatalf("comparison drift %v\n%s", err, data)
	}
}

// Stress ownership changes, ties and root loss without disk traffic.
func TestPlanner(t *testing.T) {
	rng := rand.New(rand.NewSource(92631))
	for _, q := range []int64{1, 2, 7, 41, 48, Slots} {
		for _, keys := range []int{1, 5, 17, 67, 157, 513} {
			p := planner{ticks: q}
			live := map[uint64]Record{}
			for i := 0; i < 400; i++ {
				batch := map[uint64]Record{}
				var before [][]job
				for _, f := range p.view() {
					before = append(before, slices.Clone(f.rows))
				}
				if i%9 == 0 && len(p.pools) > 0 {
					for _, x := range p.pools[rng.Intn(len(p.pools))].root.rows {
						batch[x.key] = Record{Key: x.key}
					}
				} else if i%4 != 0 {
					for n := 1 + rng.Intn(keys); n > 0; n-- {
						k := uint64(rng.Intn(keys))
						batch[k] = Record{Key: k}
					}
				}
				for k, v := range batch {
					live[k] = v
				}
				if p.advance(batch) > int(q) {
					t.Fatal("too many wakes")
				}
				auditPlan(t, &p, live)
				loc := map[uint64]*file{}
				for _, f := range p.view() {
					for _, x := range f.rows {
						loc[x.key] = f
					}
				}
				var input *file
				for k := range batch {
					if input != nil && input != loc[k] {
						t.Fatal("split batch")
					}
					input = loc[k]
				}
				for _, f := range before {
					var owner *file
					for _, x := range f {
						if _, stale := batch[x.key]; stale {
							continue
						}
						if owner != nil && owner != loc[x.key] {
							t.Fatal("split survivors")
						}
						owner = loc[x.key]
					}
				}
			}
		}
	}
}
