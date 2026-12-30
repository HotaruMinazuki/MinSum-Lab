package paged

import (
	"bytes"
	"encoding/json"
	"errors"
	"math"
	"math/rand"
	"os"
	"path/filepath"
	"slices"
	"sync"
	"testing"
)

func rec(k uint64, version int, del bool) Record {
	r := Record{Key: k, Delete: del}
	for i := range r.Value {
		r.Value[i] = byte(int(k)*13 + version*97 + i)
	}
	return r
}

func span(start uint64, n, v int) []Record {
	out := make([]Record, n)
	for i := range out {
		out[i] = rec(start+uint64(i), v, false)
	}
	return out
}

func auditPlan(t *testing.T, p *planner, expected map[uint64]Record) {
	t.Helper()
	seen := map[uint64]bool{}
	for _, q := range p.pools {
		for _, f := range q.files() {
			if len(f.rows) == 0 || q.wake < 0 || q.wake > f.due || f.due > q.root.due {
				t.Fatalf("bad deadline %d %d %d, n=%d", q.wake, f.due, q.root.due, len(f.rows))
			}
			var pending []int64
			for _, x := range f.rows {
				_, ok := expected[x.key]
				if seen[x.key] || !ok || x.at < -1 {
					t.Fatalf("bad job %+v", x)
				}
				seen[x.key] = true
				if x.at >= 0 {
					pending = append(pending, x.at)
				}
			}
			slices.Sort(pending)
			for i, a := range pending {
				if a+int64(len(pending)-i) > f.due {
					t.Fatalf("not enough room at %d (due %d)", a, f.due)
				}
			}
		}
	}
	if len(seen) != len(expected) {
		t.Fatal("missing job")
	}
}

type trial struct {
	Name    string
	Compact bool
	Stats   Stats
}

func play(t *testing.T, name string, compact bool) trial {
	t.Helper()
	s, err := New(t.TempDir(), compact)
	if err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := s.Close(); err != nil {
			t.Fatal(err)
		}
	}()
	expected := map[uint64]Record{}
	step := func(in []Record, k uint64) {
		t.Helper()
		for _, v := range in {
			expected[v.Key] = v
		}
		v, ok := expected[k]
		ok = ok && !v.Delete
		old := s.Stats()
		got, present, e := s.Step(in, k)
		if e != nil || present != ok || (ok && got != v) || (!ok && got != (Record{})) {
			t.Fatalf("%s compact=%t step=%d key=%d got=%+v,%v,%v expected=%+v,%v", name, compact, old.Queries+1, k, got, present, e, v, ok)
		}
		st := s.Stats()
		if st.Fresh-st.Replaced != st.Live || st.Live != st.Jobs || st.Live != uint64(len(expected)) || st.Born+st.Files > 2*st.Batches || st.Scans+st.Pages > st.Writes || st.Extra*(3*Slots) > st.Replaced || st.Probes-old.Probes != st.Files || st.Wakes-old.Wakes > uint64(s.plan.ticks) || st.PeakPages < old.Pages+st.Writes-old.Writes {
			t.Fatalf("account mismatch %+v", st)
		}
		if compact && Slots*st.Pages > 4*(st.Live+Slots*st.Files) {
			t.Fatal("space cap")
		}
		auditPlan(t, &s.plan, expected)
		var disk uint64
		for _, r := range s.files {
			info, e := os.Stat(r.path)
			if e != nil || info.Size() != int64(len(r.last))*PageBytes || len(r.last) != pages(r.rows) {
				t.Fatalf("bad run size %v", e)
			}
			disk += uint64(len(r.last))
		}
		if disk != st.Pages || st.Files != uint64(len(s.owned)) {
			t.Fatal("files left over")
		}
	}
	switch name {
	case "sparse":
		step(nil, 1)
		step(span(0, 4097, 1), 4096)
		step(span(0, 4096, 2), 4096)
		if compact != (s.stats.Cleanings == 1) {
			t.Fatalf("expected a cleanup iff compact %+v", s.stats)
		}
		step([]Record{rec(0, 3, false), rec(0, 4, true), rec(4095, 4, true)}, 0)
		step([]Record{rec(4095, 5, true), rec(4095, 6, false)}, 4095)
		for _, k := range []uint64{63, 64, 1024, 4094, 4096, 4097, math.MaxUint64} {
			step(nil, k)
		}
	case "hot":
		for i := 0; i < 1024; i++ {
			step([]Record{rec(math.MaxUint64, i, i%7 == 0)}, math.MaxUint64)
		}
		if s.stats.Jobs != 1 || s.stats.Pages != 1 || s.stats.PeakPages != 2 {
			t.Fatal("history retained")
		}
	case "mixed":
		rng := rand.New(rand.NewSource(3435))
		step(span(0, 1537, 0), 1536)
		for i := 1; i <= 260; i++ {
			var data []Record
			if i%5 != 0 {
				lengths := []int{1, 2, 12, 37, 48, 63, 64, 65, 122, 511}
				n := lengths[rng.Intn(len(lengths))]
				for j := 0; j < n; j++ {
					data = append(data, rec(uint64(rng.Intn(2049)), i+j, rng.Intn(5) == 0))
				}
			}
			step(data, uint64(rng.Intn(2100)))
		}
		for i := 0; i <= 2049; i++ {
			step(nil, uint64(i))
		}
		if s.stats.Scans == 0 || s.stats.PeakBuffers < 3 {
			t.Fatal("no fan-in")
		}
	case "read_tail":
		for i := 0; i < 128; i++ {
			step(span(uint64(128*i), 128, i), uint64(128*i+127))
		}
		for i := 0; i < 1024; i++ {
			step(nil, uint64(i*13))
		}
	default:
		t.Fatal("bad trace")
	}
	entries, err := os.ReadDir(s.dir)
	if err != nil || len(entries) != len(s.files) {
		t.Fatal("retired file reachable")
	}
	return trial{name, compact, s.Stats()}
}

func TestTrials(t *testing.T) {
	var results []trial
	for _, name := range []string{"sparse", "hot", "mixed", "read_tail"} {
		for _, c := range []bool{false, true} {
			results = append(results, play(t, name, c))
		}
	}
	data, err := json.MarshalIndent(results, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	data = append(data, '\n')
	if os.Getenv("PAGED_REGENERATE") == "1" {
		if err = os.WriteFile("trials.json", data, 0644); err != nil {
			t.Fatal(err)
		}
	}
	ref, err := os.ReadFile("trials.json")
	if err != nil || !bytes.Equal(data, bytes.ReplaceAll(ref, []byte("\r\n"), []byte("\n"))) {
		t.Fatalf("trace drift %v\n%s", err, data)
	}
}

func TestPrune(t *testing.T) {
	p := planner{pools: []*pool{{root: &file{7, []job{{0, 6}}}, rest: []*file{{4, []job{{1, 2}, {2, 3}}}}, wake: 3}}, ticks: 41}
	p.prune(map[uint64]Record{0: {}, 1: {}})
	auditPlan(t, &p, map[uint64]Record{2: {}})
	if p.pools[0].wake != 3 || p.pools[0].root.due != 7 || p.pools[0].root.rows[0].at != 3 {
		t.Fatal("bad promotion")
	}
}

func TestPoison(t *testing.T) {
	for _, trunc := range []bool{false, true} {
		s, e := New(t.TempDir(), true)
		if e != nil {
			t.Fatal(e)
		}
		if _, _, e = s.Step(span(0, 100, 1), 0); e != nil {
			t.Fatal(e)
		}
		path := s.files[0].path
		if trunc {
			e = os.Truncate(path, 2)
		} else {
			var f *os.File
			f, e = os.OpenFile(path, os.O_WRONLY, 0)
			if e == nil {
				_, e = f.WriteAt([]byte{77}, 0)
				f.Close()
			}
		}
		if e != nil {
			t.Fatal(e)
		}
		if _, _, e = s.Step(nil, 0); e == nil {
			t.Fatal("corrupt slot accepted")
		}
		if _, _, e = s.Step(span(0, 100, 3), 5); e == nil {
			t.Fatal("poison ignored")
		}
		if e = s.Close(); e != nil {
			t.Fatal(e)
		}
	}
}

func TestConcurrencyAndClose(t *testing.T) {
	parent := t.TempDir()
	s, e := New(parent, true)
	if e != nil {
		t.Fatal(e)
	}
	var wg sync.WaitGroup
	for w := 0; w < 4; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			for i := 0; i < 20; i++ {
				k := uint64(w*20 + i)
				r := rec(k, i, false)
				if got, ok, e := s.Step([]Record{r}, k); e != nil || !ok || got != r {
					t.Error("serialized step")
				}
				s.Stats()
			}
		}(w)
	}
	wg.Wait()
	if s.Stats().Live != 80 {
		t.Fatal("lost batch")
	}
	other := filepath.Join(s.dir, "unrelated")
	if err := os.WriteFile(other, []byte("keep"), 0600); err != nil {
		t.Fatal(err)
	}
	if s.Close() == nil {
		t.Fatal("unexpected recursive deletion")
	}
	if err := os.Remove(other); err != nil {
		t.Fatal(err)
	}
	if s.Close() != nil || s.Close() != nil {
		t.Fatal("close failed")
	}
	if _, _, err := s.Step(nil, 0); !errors.Is(err, errClosed) {
		t.Fatal("store reopened")
	}
}
