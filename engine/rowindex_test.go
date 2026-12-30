package kv

import (
	"bytes"
	"errors"
	"fmt"
	"hash/maphash"
	"testing"
	"time"
)

func TestRowIndex(t *testing.T) {
	if _, err := Open(t.TempDir(), Options{RowIndex: true}); !errors.Is(err, ErrInvalid) {
		t.Fatal(err)
	}
	for _, withHeads := range []bool{false, true} {
		for _, cacheBytes := range []int{256, 4096, 1 << 18} {
			t.Run(fmt.Sprintf("heads=%t/cache=%d", withHeads, cacheBytes), func(t *testing.T) {
				now := time.Unix(800, 0)
				o := Options{RowIndex: true, ReadOnlyMaps: true, FilterBitsPerKey: 10, CacheBytes: cacheBytes, BlockBytes: 652, Clock: func() time.Time { return now }}
				if withHeads {
					o.HeadBytes = cacheBytes / 2
					o.RetireStale = true
				}
				dir := t.TempDir()
				d := opened(t, dir, o)
				key := func(i int) []byte { return []byte(fmt.Sprintf("%072d/%05d", 123, i)) }
				for f := 0; f < 5; f++ {
					var ops []Op
					for i := 0; i < 200; i++ {
						if f > 0 && i%5 != f {
							continue
						}
						x := Op{Key: key(i), Value: bytes.Repeat([]byte{byte(i + f)}, i+1)}
						if f > 0 && i%9 == 0 {
							x.Delete = true
							x.Value = nil
						}
						if f > 0 && i%9 == 1 {
							x.TTL = time.Second
						}
						ops = append(ops, x)
					}
					must(t, d.Write(ops))
					must(t, d.Flush())
				}
				now = now.Add(2 * time.Second)
				check := func() {
					for i := 0; i < 200; i++ {
						f := i % 5
						if f > 0 && i%9 < 2 {
							absent(t, d, string(key(i)))
						} else {
							value(t, d, string(key(i)), string(bytes.Repeat([]byte{byte(i + f)}, i+1)))
						}
						absent(t, d, string(key(i))+"?")
					}
					if s := d.Stats(); s.CacheBytes > cacheBytes {
						t.Fatal(s)
					}
					must(t, d.Verify())
				}
				check()
				if cacheBytes > 4096 {
					s := d.Stats()
					if s.RowHits < 150 || s.RowSkips == 0 || s.RowIndexes != 5 {
						t.Fatal(s)
					}
				}
				all := ids(d)
				must(t, d.Merge([]uint64{all[0], all[2], all[4]}))
				check()
				must(t, d.Merge(ids(d)))
				check()
				must(t, d.Close())
				d = opened(t, dir, o)
				check()
				if d.Stats().RowChecks != 0 {
					t.Fatal("reopen must not trust volatile tables")
				}
			})
		}
	}
}

func TestRowIndexHeavyCollision(t *testing.T) {
	d := opened(t, t.TempDir(), Options{RowIndex: true, ReadOnlyMaps: true, FilterBitsPerKey: 10})
	// Every key begins its probe sequence in the same slot. At least
	// eight do not fit. Those must use the ordinary on-disk index.
	var keys []string
	for i := 0; len(keys) < 40 && i < 100000; i++ {
		k := fmt.Sprintf("x/%09d", i)
		if uint32(maphash.String(d.seed, k))%60 == 0 {
			keys = append(keys, k)
		}
	}
	if len(keys) != 40 {
		t.Fatal("insufficient test collisions")
	}
	for _, k := range keys {
		must(t, d.Put([]byte(k), []byte(k)))
	}
	must(t, d.Flush())
	for _, k := range keys {
		value(t, d, k, k)
	}
	if s := d.Stats(); s.RowHits != 32 || s.RowAbstains != 8 || s.PointBlocks != 40 {
		t.Fatal(s)
	}
	// Deliberately present the same fingerprint with a different full key.
	r := d.runs[0]
	v, _, n, err := r.readIndex(d, []byte("absent"), maphash.String(d.seed, keys[0]))
	must(t, err)
	if v.seq != 0 || n == 0 || d.Stats().RowCollisions == 0 {
		t.Fatal(d.Stats())
	}
	// A damaged in-memory reference checksum may not return unverified data.
	p := d.cache.get(rowKey(r.ID))
	p[12] ^= 1
	_, err = d.Get([]byte(keys[0]))
	wantErr(t, err, ErrCorrupt)
	p[12] ^= 1
	value(t, d, keys[0], keys[0])
}

func TestRowIndexReservation(t *testing.T) {
	d := opened(t, t.TempDir(), Options{RowIndex: true, ReadOnlyMaps: true, CacheBytes: 2048})
	b := &builder{d: d}
	c := &builder{d: d}
	b.startDirectory(50)
	c.startDirectory(50)
	if len(b.directory) == 0 || c.directory != nil {
		t.Fatal("wrong reservations")
	}
	d.cache.put(filterKey(22), make([]byte, 1000))
	if d.cache.get(filterKey(22)) != nil || d.Stats().CacheBytes > 2048 {
		t.Fatal("overcommit")
	}
	b.finishDirectory(false)
	if d.cache.pending != 0 || d.Stats().CacheBytes != 0 {
		t.Fatal("leaked reservation")
	}
	c.startDirectory(50)
	c.indexRecord("x", 1<<32, []byte("unused"))
	if c.directory != nil || d.cache.pending != 0 || d.Stats().CacheBytes != 0 {
		t.Fatal("unrepresentable offset")
	}
}
