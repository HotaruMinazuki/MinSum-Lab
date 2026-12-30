package kv

import (
	"fmt"
	"math/rand"
	"sort"
	"testing"
)

func TestWALHardBound(t *testing.T) {
	path := t.TempDir()
	opts := Options{MemTableBytes: 4096, MaxWALBytes: 128, MaxRuns: 4, NoSync: true}
	d := opened(t, path, opts)
	for i := 0; i < 32; i++ {
		must(t, d.Put([]byte("k"), []byte{byte(i)}))
		s := d.Stats()
		if s.WALSize > 128 || s.PeakWALSize > 128 || s.MemBytes > 130 {
			t.Fatal(s)
		}
	}
	s := d.Stats()
	if s.WALTriggeredFlushes != 15 || s.WALSize != 86 || s.PeakWALSize != 86 || s.WALBytes != 32*43 {
		t.Fatal(s)
	}
	wantErr(t, d.Put([]byte("k"), make([]byte, 87)), ErrLimit)
	value(t, d, "k", string([]byte{31}))
	must(t, d.Close())
	bad, e := Open(path, Options{MaxWALBytes: 85})
	if bad != nil {
		bad.Close()
		t.Fatal("opened over bound")
	}
	wantErr(t, e, ErrLimit)
	d = opened(t, path, opts)
	value(t, d, "k", string([]byte{31}))
	if d.Stats().PeakWALSize != 86 {
		t.Fatal(d.Stats())
	}
}

func TestAVLInvariants(t *testing.T) {
	const n = 10000
	for _, mode := range []string{"ascending", "descending", "shuffled"} {
		t.Run(mode, func(t *testing.T) {
			d := &DB{mem: map[string]*memNode{}}
			rng := rand.New(rand.NewSource(27))
			order := rng.Perm(n)
			for i := range order {
				if mode == "ascending" {
					order[i] = i
				}
				if mode == "descending" {
					order[i] = n - 1 - i
				}
			}
			key := func(i int) string { return fmt.Sprintf("k%09d", i) }
			for i, j := range order {
				d.apply(record{key: key(j), seq: uint64(i + 1)})
			}
			for i, j := range order {
				d.apply(record{key: key(j), seq: uint64(n + i + 1), dead: j%7 == 0})
			}
			var previous string
			count, weight := 0, 0
			var check func(*memNode) int
			check = func(node *memNode) int {
				if node == nil {
					return 0
				}
				left := check(node.left)
				k := node.row.key
				if k <= previous || d.mem[k] != node || node.row.seq <= n {
					t.Fatalf("order or identity %s", k)
				}
				previous = k
				count++
				weight += node.row.charge()
				right := check(node.right)
				if left-right > 1 || right-left > 1 || node.height != 1+max(left, right) {
					t.Fatalf("height %s", k)
				}
				return node.height
			}
			check(d.root)
			if count != n || d.memBytes != weight {
				t.Fatal(count, weight, d.memBytes)
			}
			for j := 0; j < 500; j++ {
				a := rng.Intn(n)
				b := min(a+rng.Intn(20), n)
				it := seek(d.root, []byte(key(a)), []byte(key(b)))
				for i := a; i < b; i++ {
					r, ok := it.next()
					if !ok || r.key != key(i) {
						t.Fatalf("cursor at %d", i)
					}
				}
				if _, ok := it.next(); ok {
					t.Fatal("passed end")
				}
			}
		})
	}
}

// Reproduce the previous filter-and-sort approach solely for an isolated
// CPU/allocation comparison. It does not execute inside the storage engine.
var sink uint64

func BenchmarkMemTableShortRange(b *testing.B) {
	for _, n := range []int{1024, 16384} {
		d := &DB{mem: map[string]*memNode{}}
		key := func(i int) string { return fmt.Sprintf("%09d", i) }
		for i := 0; i < n; i++ {
			d.apply(record{key: key(i), seq: uint64(i + 1)})
		}
		start, end := []byte(key(n/2)), []byte(key(n/2+16))
		b.Run(fmt.Sprintf("avl/%d", n), func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				it := seek(d.root, start, end)
				for r, ok := it.next(); ok; r, ok = it.next() {
					sink += r.seq
				}
			}
		})
		b.Run(fmt.Sprintf("filter-sort/%d", n), func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				rows := make([]record, 0, len(d.mem))
				for _, node := range d.mem {
					r := node.row
					if r.key >= string(start) && r.key < string(end) {
						rows = append(rows, r)
					}
				}
				sort.Slice(rows, func(i, j int) bool { return rows[i].key < rows[j].key })
				for _, r := range rows {
					sink += r.seq
				}
			}
		})
	}
}
