package kv

import (
	"bytes"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func TestReadViewsFiltersAndLifetime(t *testing.T) {
	for _, mapped := range []bool{false, true} {
		for _, budget := range []int{-1, 256, 1 << 17} {
			t.Run(fmt.Sprintf("mapped%v-cache%d", mapped, budget), func(t *testing.T) {
				dir := t.TempDir()
				now := time.Unix(1, 0)
				o := Options{CacheBytes: budget, MemTableBytes: 256 << 10, BlockBytes: 384,
					ReadOnlyMaps: mapped, FilterBitsPerKey: 12, MeterPointReads: true, DropTombstonesOnFullMerge: true,
					Clock: func() time.Time { return now }}
				d := opened(t, dir, o)
				key := func(i int) []byte { return []byte(fmt.Sprintf("%055d-%04d", 123, i)) }
				var ops []Op
				for i := 0; i < 900; i += 2 {
					ops = append(ops, Op{Key: key(i), Value: []byte(fmt.Sprintf("value-%d", i))})
				}
				must(t, d.Write(ops))
				must(t, d.Flush())
				got, err := d.Get(key(4))
				must(t, err)
				got[0] = 'X'
				for i := 0; i < 900; i++ {
					if i%2 == 0 {
						value(t, d, string(key(i)), fmt.Sprintf("value-%d", i))
					} else {
						absent(t, d, string(key(i)))
					}
				}
				s := d.Stats()
				if (s.MappedRequestBytes > 0) != mapped || s.LowCostPointReads == 0 || s.Ticks >= s.Gets {
					t.Fatal(s)
				}
				if budget > 1024 && (s.FilterTests < 800 || s.FilterSkips < 400) {
					t.Fatal(s)
				}
				if budget < 1024 && s.FilterTests != 0 {
					t.Fatal(s)
				}
				if budget > 0 && s.CacheBytes > budget {
					t.Fatal(s)
				}
				must(t, d.Write([]Op{
					{Key: key(2), Delete: true}, {Key: key(4), Value: []byte("short"), TTL: time.Second},
					{Key: key(50), Value: []byte("forever")}, {Key: key(148), Value: []byte("later")},
				}))
				must(t, d.Flush())
				now = now.Add(2 * time.Second)
				must(t, d.Put(key(18), []byte("new")))
				must(t, d.Flush())
				active := ids(d)
				must(t, d.Merge([]uint64{active[0], active[2]}))
				check := func() {
					absent(t, d, string(key(2)))
					absent(t, d, string(key(4)))
					value(t, d, string(key(18)), "new")
					value(t, d, string(key(50)), "forever")
					value(t, d, string(key(148)), "later")
					value(t, d, string(key(400)), "value-400")
					must(t, d.Verify())
				}
				check()
				// Results must remain valid after views are unmapped.
				var sample []byte
				must(t, d.Scan(key(148), key(151), func(k, v []byte) bool { sample = v; return false }))
				must(t, d.Merge(ids(d)))
				check()
				must(t, d.Close())
				if string(sample) != "later" || string(got) != "Xalue-4" {
					t.Fatal("value was borrowed")
				}
				d = opened(t, dir, o)
				check()
				if d.Stats().FilterTests != 0 {
					t.Fatal("stale filter survived close")
				}
				must(t, d.Put(key(2), []byte("reborn")))
				must(t, d.Flush())
				value(t, d, string(key(2)), "reborn")
			})
		}
	}
}

func TestMappedConcurrentRetirement(t *testing.T) {
	o := Options{ReadOnlyMaps: true, FilterBitsPerKey: 12, MeterPointReads: true, CacheBytes: 1 << 16,
		MemTableBytes: 32 << 10, BlockBytes: 256, MaxRuns: 5, MaxMergeRuns: 4, NoSync: true,
		Policy: &Deadline{BytesPerUnit: 128, CarryBase: true}, Background: true}
	dir := t.TempDir()
	d := opened(t, dir, o)
	must(t, d.Put([]byte("anchor"), []byte("forever")))
	must(t, d.Flush())
	var done atomic.Bool
	var wg sync.WaitGroup
	for i := 0; i < 5; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for !done.Load() {
				val, e := d.Get([]byte("anchor"))
				if e != nil || string(val) != "forever" {
					t.Errorf("anchor lost: %v", e)
					return
				}
				seen := false
				e = d.Scan([]byte("a"), []byte("b"), func(k, v []byte) bool {
					if bytes.Equal(k, []byte("anchor")) {
						seen = string(v) == "forever"
					}
					return true
				})
				if !seen || e != nil {
					t.Errorf("range: %v", e)
					return
				}
			}
		}()
	}
	defer func() { done.Store(true); wg.Wait() }()
	for step := 0; step < 32; step++ {
		x := []Op{{Key: []byte("0"), Value: []byte("0")}}
		for j := 0; j < 50; j++ {
			x = append(x, Op{Key: []byte(fmt.Sprintf("k-%04d", j)), Value: []byte(fmt.Sprint(step))})
		}
		must(t, d.Write(x))
		must(t, d.Flush())
	}
	done.Store(true)
	wg.Wait()
	must(t, d.Verify())
	s := d.Stats()
	if s.CleanupError != "" || s.BackgroundError != "" || s.MappedRequestBytes == 0 || s.Merges == 0 || s.CacheBytes > o.CacheBytes {
		t.Fatal(s)
	}
	must(t, d.Close())
	d = opened(t, dir, o)
	value(t, d, "anchor", "forever")
	value(t, d, "k-0002", "31")
	_, err := d.Get([]byte("k-1000"))
	if !errors.Is(err, ErrNotFound) {
		t.Fatal(err)
	}
}

func TestInvalidFilterOption(t *testing.T) {
	for _, b := range []int{-1, 21} {
		if _, err := Open(t.TempDir(), Options{FilterBitsPerKey: b}); !errors.Is(err, ErrInvalid) {
			t.Fatal(err)
		}
	}
}
