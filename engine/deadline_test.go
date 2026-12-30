package kv

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"sort"
	"strings"
	"testing"
	"time"
)

// The corresponding independent Python scheduler generates only the summary.
// Trace construction is duplicated so the check exercises every decision.
func TestDeadlineLanguageAgreement(t *testing.T) {
	v, err := os.ReadFile("testdata/controller.json")
	if err != nil {
		t.Fatal(err)
	}
	var target struct {
		Cases, Steps int
		Digest       string
	}
	if err = json.Unmarshal(v, &target); err != nil {
		t.Fatal(err)
	}
	h := sha256.New()
	cases, steps := 0, 0
	check := func(weights []int) {
		cases++
		var a Deadline
		a.CarryBase = true
		a.BytesPerUnit = 1
		s := Snapshot{MaxMergeRuns: 8}
		for _, w := range weights {
			steps++
			s.Ticks++
			if w > 0 {
				s.Runs = append(s.Runs, RunInfo{ID: uint64(len(s.Runs) + 1), CreatedTick: s.Ticks, DataBytes: uint64(w)})
			}
			a.Pick(s)
			var groups [][]uint64
			for _, p := range a.plan.pools {
				if p.wake < 4*s.Ticks || p.end < p.wake || p.base == 0 {
					t.Fatal("invalid clock", p)
				}
				for _, f := range p.pieces {
					g := append([]uint64(nil), f.ids...)
					sort.Slice(g, func(i, j int) bool { return g[i] < g[j] })
					groups = append(groups, g)
				}
			}
			sort.Slice(groups, func(i, j int) bool { return groups[i][0] < groups[j][0] })
			for _, group := range groups {
				for j, id := range group {
					if j != 0 {
						fmt.Fprint(h, ",")
					}
					fmt.Fprint(h, id)
				}
				fmt.Fprint(h, ";")
			}
			fmt.Fprint(h, "\n")
		}
	}
	check([]int{5, 3, 2, 5, 0, 0, 0, 0, 0})
	check(append([]int{7, 2, 4, 1, 27, 15, 9, 1, 1, 1, 1, 1}, make([]int, 110)...))
	check(append([]int{1, 0, 0, 0, 0, 300, 1, 5, 1, 73, 28, 12, 7, 6, 5, 4, 3, 2, 1}, make([]int, 150)...))
	for _, n := range []int{1, 2, 3, 7, 23, 29, 57} {
		row := make([]int, 296)
		for i := 0; i < 96; i++ {
			row[i] = n
		}
		check(row)
	}
	state := uint32(3495587)
	for i := 0; i < 640; i++ {
		row := make([]int, 128)
		for j := range row {
			state = 1664525*state + 1013904223
			level := (state >> 23) % 9
			if state%8 > 1 {
				row[j] = int((state>>11)%(1<<level)) + 1
			}
		}
		check(row)
	}
	got := fmt.Sprintf("%x", h.Sum(nil))
	t.Logf("cases=%d steps=%d sha256=%s", cases, steps, got)
	if got != target.Digest || cases != target.Cases || steps != target.Steps {
		t.Fatal("cross-language mismatch", target)
	}
}

func TestDeadlineReconcileAndReopen(t *testing.T) {
	for _, carry := range []bool{true, false} {
		t.Run(fmt.Sprint(carry), func(t *testing.T) {
			dir := t.TempDir()
			a := &Deadline{CarryBase: carry, BytesPerUnit: 1024}
			opts := Options{Policy: a, NoSync: true, VerifyOnOpen: true, BlockBytes: 512, MemTableBytes: 16384, MaxRuns: 7, MaxMergeRuns: 3}
			db := opened(t, dir, opts)
			do := func(n int) {
				for k := 0; k < n; k++ {
					ok, e := db.CompactOnce(context.Background())
					if e != nil {
						t.Fatal(e)
					}
					if !ok {
						break
					}
				}
			}
			want := map[string]string{}
			for i := 0; i < 90; i++ {
				for q := 0; q < 24; q++ {
					k := fmt.Sprintf("key/%03d", (i*17+q)%91)
					v := strings.Repeat(fmt.Sprintf("%02d", i), 2+(i+q)%113)
					if e := db.Put([]byte(k), []byte(v)); e != nil {
						t.Fatal(e)
					}
					want[k] = v
				}
				if e := db.Flush(); e != nil {
					t.Fatal(e)
				}
				if i%10 == 5 && len(db.Runs()) >= 2 {
					runs := db.Runs()
					if e := db.Merge([]uint64{runs[0].ID, runs[len(runs)-1].ID}); e != nil {
						t.Fatal(e)
					}
				}
				for read := 0; read < i%20; read++ {
					key := fmt.Sprintf("key/%03d", i*read%91)
					if v, ok := want[key]; ok {
						got, e := db.Get([]byte(key))
						if e != nil || string(got) != v {
							t.Fatal(e, key)
						}
					}
				}
				if i%4 == 0 {
					do(3)
				}
			}
			do(10)
			if db.Stats().Merges == 0 || a.Stats().Activations == 0 {
				t.Fatal("no work")
			}
			if e := db.Close(); e != nil {
				t.Fatal(e)
			}
			b := &Deadline{CarryBase: carry, BytesPerUnit: 1024}
			opts.Policy = b
			db = opened(t, dir, opts)
			for key, v := range want {
				got, e := db.Get([]byte(key))
				if e != nil || string(got) != v {
					t.Fatal(e, key)
				}
			}
			do(10)
			if e := db.Verify(); e != nil {
				t.Fatal(e)
			}
			if e := db.Close(); e != nil {
				t.Fatal(e)
			}
			t.Log("before", a.Stats(), "reopen", b.Stats())
		})
	}
}

func TestDeadlineBackgroundFlush(t *testing.T) {
	p := &Deadline{BytesPerUnit: 1024, CarryBase: true}
	db := opened(t, t.TempDir(), Options{Policy: p, Background: true, NoSync: true, MaxRuns: 8, MaxMergeRuns: 3})
	for i := 0; i < 25; i++ {
		if err := db.Put([]byte{byte(i)}, []byte{byte(i + 1)}); err != nil {
			t.Fatal(err)
		}
		if err := db.Flush(); err != nil {
			t.Fatal(err)
		}
		for j := 0; j < 3; j++ {
			if _, err := db.Get([]byte{byte(i)}); err != nil {
				t.Fatal(err)
			}
		}
	}
	until := time.Now().Add(3 * time.Second)
	for time.Now().Before(until) && db.Stats().Merges == 0 {
		time.Sleep(time.Millisecond)
	}
	if e := db.Verify(); e != nil {
		t.Fatal(e)
	}
	if e := db.Close(); e != nil {
		t.Fatal(e)
	}
	if db.Stats().BackgroundError != "" || db.Stats().Merges == 0 {
		t.Fatalf("%+v", db.Stats())
	}
}

func TestDeadlineExtremeClock(t *testing.T) {
	for _, carry := range []bool{true, false} {
		p := &Deadline{CarryBase: carry}
		s := Snapshot{Ticks: 1, MaxMergeRuns: 8, Runs: []RunInfo{{ID: 1, DataBytes: 64, CreatedTick: 1}}}
		if ids := p.Pick(s); len(ids) != 0 {
			t.Fatal(ids)
		}
		s.Ticks = 1 << 50
		s.Runs = append(s.Runs, RunInfo{ID: 2, DataBytes: 64, CreatedTick: s.Ticks})
		p.Pick(s)
		if p.Stats().TurnsSkipped < 1<<47 {
			t.Fatal("scheduler iterated idle cycles", p.Stats())
		}
	}
}
