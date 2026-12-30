package kv

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"reflect"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func must(t testing.TB, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}
func wantErr(t testing.TB, err, target error) {
	t.Helper()
	if !errors.Is(err, target) {
		t.Fatalf("want %v, got %v", target, err)
	}
}
func opened(t testing.TB, path string, opts Options) *DB {
	t.Helper()
	d, err := Open(path, opts)
	must(t, err)
	t.Cleanup(func() {
		if err := d.Close(); err != nil {
			t.Error(err)
		}
	})
	return d
}
func value(t testing.TB, d *DB, key, want string) {
	t.Helper()
	got, err := d.Get([]byte(key))
	must(t, err)
	if string(got) != want {
		t.Fatalf("key %x got %q want %q", key, got, want)
	}
}
func absent(t testing.TB, d *DB, key string) {
	t.Helper()
	_, err := d.Get([]byte(key))
	wantErr(t, err, ErrNotFound)
}
func pairs(t testing.TB, d *DB, start, end []byte) []string {
	t.Helper()
	var out []string
	must(t, d.Scan(start, end, func(k, v []byte) bool {
		out = append(out, string(k), string(v))
		return true
	}))
	return out
}
func ids(d *DB) []uint64 {
	var out []uint64
	for _, r := range d.Runs() {
		out = append(out, r.ID)
	}
	return out
}

func TestBasicOwnershipAndReopen(t *testing.T) {
	dir := t.TempDir()
	d := opened(t, dir, Options{})
	_, err := Open(dir, Options{})
	wantErr(t, err, ErrLocked)
	key, val := []byte("key"), []byte("value")
	must(t, d.Write([]Op{{Key: key, Value: []byte("old")}, {Key: key, Value: val}, {Key: nil, Value: nil}}))
	key[0] = 'x'
	val[0] = 'x'
	value(t, d, "key", "value")
	value(t, d, "", "")
	v, err := d.Get([]byte("key"))
	must(t, err)
	v[0] = 'x'
	value(t, d, "key", "value")
	wantErr(t, d.Write([]Op{{Key: []byte("no")}, {Key: []byte("key"), Delete: true, Value: []byte("bad")}}), ErrInvalid)
	absent(t, d, "no")
	wantErr(t, d.PutTTL(nil, nil, 0), ErrInvalid)
	must(t, d.Sync())
	must(t, d.Close())
	must(t, d.Close())
	wantErr(t, d.Put(nil, nil), ErrClosed)
	_, err = d.Get(nil)
	wantErr(t, err, ErrClosed)
	d = opened(t, dir, Options{})
	if d.Stats().RecoveryBatches != 1 {
		t.Fatal(d.Stats())
	}
	value(t, d, "key", "value")
	value(t, d, "", "")
	must(t, d.Flush())
	must(t, d.Verify())
	if d.Stats().WALSize != 0 || d.Stats().LastSeq != 3 {
		t.Fatal(d.Stats())
	}
	must(t, d.Close())
	d = opened(t, dir, Options{VerifyOnOpen: true})
	value(t, d, "key", "value")
	value(t, d, "", "")
}

func TestBinaryKeysPrefixesAndIndex(t *testing.T) {
	o := Options{BlockBytes: 128, CacheBytes: 4096, MemTableBytes: 2 << 20, NoSync: true}
	dir := t.TempDir()
	d := opened(t, dir, o)
	keys := []string{"", "a", "a\x00", "a\xff", "a\xff\xff", "b", "\xff", "\xff\x00", "\xff\xff", "\xff\xff\x00"}
	for i := 0; i < 275; i++ {
		keys = append(keys, strings.Repeat("z", 80)+fmt.Sprintf("%04d", i))
	}
	keys = append(keys, strings.Repeat("q", maxKeyBytes))
	rng := rand.New(rand.NewSource(76))
	for _, i := range rng.Perm(len(keys)) {
		k := keys[i]
		must(t, d.Put([]byte(k), []byte("v"+k)))
	}
	must(t, d.Flush())
	if d.Runs()[0].Blocks < 200 {
		t.Fatal("did not exercise multiple index pages")
	}
	must(t, d.Verify())
	sort.Strings(keys)
	for _, k := range keys {
		value(t, d, k, "v"+k)
	}
	absent(t, d, "a\x01")
	absent(t, d, strings.Repeat("z", 80)+"0054\x00")
	for _, prefix := range []string{"", "a", "a\xff", "\xff", "\xff\xff", "\xff\xff\xff", strings.Repeat("z", 81)} {
		var got, want []string
		for _, k := range keys {
			if strings.HasPrefix(k, prefix) {
				want = append(want, k)
			}
		}
		must(t, d.Prefix([]byte(prefix), func(k, v []byte) bool {
			got = append(got, string(k))
			if string(v) != "v"+string(k) {
				t.Fatalf("mismatched prefix value")
			}
			v[0] = '?'
			return true
		}))
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("prefix %x: got %d keys want %d", prefix, len(got), len(want))
		}
	}
	if got := pairs(t, d, []byte("a"), []byte("a\xff")); !reflect.DeepEqual(got, []string{"a", "va", "a\x00", "va\x00"}) {
		t.Fatal(got)
	}
	if got := pairs(t, d, nil, []byte{}); len(got) != 0 {
		t.Fatalf("unexpected %d", len(got))
	}
	visits := 0
	must(t, d.Scan(nil, nil, func(_, _ []byte) bool { visits++; return visits < 3 }))
	if visits != 3 {
		t.Fatal(visits)
	}
	value(t, d, "a", "va")
	value(t, d, "a", "va")
	if d.Stats().CacheBytes > o.CacheBytes || d.Stats().CacheHits == 0 {
		t.Fatal(d.Stats())
	}
}

func TestNonadjacentMergeExpirationAndNoResurrection(t *testing.T) {
	now := time.Unix(100, 0)
	dir := t.TempDir()
	opts := Options{Clock: func() time.Time { return now }, DropTombstonesOnFullMerge: true, VerifyOnOpen: true}
	d := opened(t, dir, opts)
	must(t, d.Write([]Op{{Key: []byte("m"), Value: []byte("old")}, {Key: []byte("e"), Value: []byte("old")}, {Key: []byte("x"), Value: []byte("old")}}))
	must(t, d.Flush())
	must(t, d.Write([]Op{{Key: []byte("m"), Value: []byte("middle")}, {Key: []byte("e"), Value: []byte("temporary"), TTL: time.Second}, {Key: []byte("x"), Delete: true}}))
	must(t, d.Flush())
	must(t, d.Put([]byte("z"), []byte("high")))
	must(t, d.Flush())
	all := ids(d)
	must(t, d.Merge([]uint64{all[2], all[0]}))
	value(t, d, "m", "middle")
	value(t, d, "e", "temporary")
	absent(t, d, "x")
	now = now.Add(time.Second)
	absent(t, d, "e")
	must(t, d.Put([]byte("a"), []byte("new")))
	must(t, d.Flush())
	all = ids(d)
	must(t, d.Merge([]uint64{all[0], all[2]}))
	if d.Stats().DroppedTombstones != 0 {
		t.Fatal("unsafe partial GC")
	}
	must(t, d.Close())
	d = opened(t, dir, opts)
	absent(t, d, "x")
	absent(t, d, "e")
	must(t, d.Merge(ids(d)))
	if d.Stats().DroppedTombstones != 2 {
		t.Fatal(d.Stats())
	}
	if got := pairs(t, d, nil, nil); !reflect.DeepEqual(got, []string{"a", "new", "m", "middle", "z", "high"}) {
		t.Fatal(got)
	}
	must(t, d.Write([]Op{{Key: []byte("a"), Delete: true}, {Key: []byte("m"), Delete: true}, {Key: []byte("z"), Delete: true}}))
	must(t, d.Flush())
	must(t, d.Merge(ids(d)))
	if len(ids(d)) != 0 {
		t.Fatal("fully dead runs should vanish")
	}
	seq := d.Stats().LastSeq
	must(t, d.Close())
	d = opened(t, dir, opts)
	if d.Stats().LastSeq != seq || len(pairs(t, d, nil, nil)) != 0 {
		t.Fatal(d.Stats())
	}
	must(t, d.Put([]byte("e"), []byte("reinserted")))
	value(t, d, "e", "reinserted")
}

type referenceValue struct {
	v       string
	expires int64
}

func TestDifferential(t *testing.T)     { differential(t, false) }
func TestHeadDifferential(t *testing.T) { differential(t, true) }
func differential(t *testing.T, heads bool) {
	const seed = 20261230
	rng := rand.New(rand.NewSource(seed))
	dir := t.TempDir()
	now := time.Unix(10, 0)
	opts := Options{NoSync: true, MemTableBytes: 8192, BlockBytes: 257, MaxRuns: 6, MaxMergeRuns: 4,
		CacheBytes: 4096, VerifyOnOpen: true, DropTombstonesOnFullMerge: true, Clock: func() time.Time { return now }}
	if heads {
		opts.CacheBytes, opts.HeadBytes = 24576, 16384
		opts.ReadOnlyMaps, opts.RetireStale, opts.RowIndex = true, true, true
		opts.FilterBitsPerKey = 12
	}
	d := opened(t, dir, opts)
	ref := map[string]referenceValue{}
	mk := func() string {
		if rng.Intn(2) == 0 {
			return fmt.Sprintf("hot/%02d", rng.Intn(10))
		}
		return fmt.Sprintf("cold/%03d", rng.Intn(300))
	}
	compare := func() {
		var keys, want []string
		for k, v := range ref {
			if v.expires == 0 || v.expires > now.UnixNano() {
				keys = append(keys, k)
			}
		}
		sort.Strings(keys)
		for _, k := range keys {
			want = append(want, k, ref[k].v)
		}
		got := pairs(t, d, nil, nil)
		if !reflect.DeepEqual(got, want) {
			t.Fatalf("seed=%d expected %d keys got %d", seed, len(want)/2, len(got)/2)
		}
		for trial := 0; trial < 25; trial++ {
			key := mk()
			v, ok := ref[key]
			if !ok || v.expires != 0 && v.expires <= now.UnixNano() {
				absent(t, d, key)
			} else {
				value(t, d, key, v.v)
			}
		}
		must(t, d.Verify())
		s := d.Stats()
		if s.Runs > opts.MaxRuns || s.CacheBytes > opts.CacheBytes || s.MemBytes > opts.MemTableBytes || s.WALSize > int64(2*opts.MemTableBytes) {
			t.Fatal(s)
		}
	}
	for step := 0; step < 1250; step++ {
		now = now.Add(time.Millisecond)
		n := 1 + rng.Intn(3)
		batch := make([]Op, n)
		for i := range batch {
			key := mk()
			op := Op{Key: []byte(key)}
			if rng.Intn(5) == 0 {
				op.Delete = true
				delete(ref, key)
			} else {
				op.Value = make([]byte, rng.Intn(200))
				rng.Read(op.Value)
				item := referenceValue{v: string(op.Value)}
				if rng.Intn(5) == 0 {
					op.TTL = time.Duration(1+rng.Intn(50)) * time.Millisecond
					item.expires = now.Add(op.TTL).UnixNano()
				}
				ref[key] = item
			}
			batch[i] = op
		}
		must(t, d.Write(batch))
		if step%83 == 0 {
			must(t, d.Flush())
		}
		if step%47 == 0 {
			all := ids(d)
			if len(all) >= 2 {
				rng.Shuffle(len(all), func(i, j int) { all[i], all[j] = all[j], all[i] })
				pick := 2 + rng.Intn(min(opts.MaxMergeRuns, len(all))-1)
				must(t, d.Merge(all[:pick]))
			}
		}
		if step%63 == 0 {
			compare()
		}
		if step%197 == 196 {
			must(t, d.Close())
			d = opened(t, dir, opts)
			compare()
		}
	}
	compare()
	t.Logf("seed=%d steps=%d final_seq=%d live_runs=%d", seed, 1250, d.Stats().LastSeq, d.Stats().Runs)
}

func TestResourceLimitsAndPressure(t *testing.T) {
	opts := Options{MemTableBytes: 1024, BlockBytes: 128, MaxRuns: 3, NoSync: true}
	d := opened(t, t.TempDir(), opts)
	wantErr(t, d.Put(nil, make([]byte, 1024)), ErrLimit)
	wantErr(t, d.Put(make([]byte, maxKeyBytes+1), nil), ErrLimit)
	for i := 0; i < 160; i++ {
		must(t, d.Put([]byte("one"), bytes.Repeat([]byte{byte(i)}, 100)))
		if d.Stats().WALSize > 2048 {
			t.Fatal("unbounded overwrite log")
		}
	}
	value(t, d, "one", string(bytes.Repeat([]byte{159}, 100)))
	s := d.Stats()
	if s.ForcedMerges == 0 || s.Runs > opts.MaxRuns {
		t.Fatal(s)
	}
	opts.MaxTempBytes = 100
	dir := t.TempDir()
	d = opened(t, dir, opts)
	for _, k := range []string{"a", "b"} {
		must(t, d.Put([]byte(k), make([]byte, 200)))
		must(t, d.Flush())
	}
	all := ids(d)
	wantErr(t, d.Merge(all), ErrLimit)
	wantErr(t, d.Merge([]uint64{all[0], all[0]}), ErrInvalid)
	wantErr(t, d.Merge([]uint64{all[1], 9999}), ErrStale)
	if !reflect.DeepEqual(all, ids(d)) {
		t.Fatal("failed merge changed inputs")
	}
	must(t, d.Verify())
	entries, err := os.ReadDir(dir)
	must(t, err)
	for _, e := range entries {
		if strings.HasSuffix(e.Name(), ".tmp") {
			t.Fatalf("leaked %s", e.Name())
		}
	}
	if d.Stats().PeakMergeBytes > opts.MaxTempBytes {
		t.Fatal(d.Stats())
	}
}

func TestCancellationAndCoalescing(t *testing.T) {
	d := opened(t, t.TempDir(), Options{Policy: AdaptiveBinary{BytesPerUnit: 1024}, MergeBytesPerSecond: 1})
	for _, k := range []string{"a", "b"} {
		must(t, d.Put([]byte(k), []byte(k)))
		must(t, d.Flush())
	}
	for i := 0; i < 7; i++ {
		absent(t, d, "z")
	}
	if s := d.Snapshot(); s.Ticks != 9 || s.Capacity != 8 {
		t.Fatal(s)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Millisecond)
	defer cancel()
	_, err := d.CompactOnce(ctx)
	wantErr(t, err, context.DeadlineExceeded)
	if d.Stats().Merges != 0 || d.Stats().Runs != 2 || d.Stats().Merging {
		t.Fatal(d.Stats())
	}
	value(t, d, "a", "a")
	result := make(chan error, 1)
	go func() { result <- d.Merge(ids(d)) }()
	deadline := time.Now().Add(2 * time.Second)
	for !d.Stats().Merging && time.Now().Before(deadline) {
		time.Sleep(time.Millisecond)
	}
	if !d.Stats().Merging {
		t.Fatal("merge did not start")
	}
	must(t, d.Close())
	wantErr(t, <-result, ErrClosed)
}

func TestFlushDuringMerge(t *testing.T) {
	dir := t.TempDir()
	d := opened(t, dir, Options{DropTombstonesOnFullMerge: true})
	must(t, d.Put([]byte("a"), []byte("v")))
	must(t, d.Flush())
	must(t, d.Delete([]byte("a")))
	must(t, d.Put([]byte("b"), []byte("b")))
	must(t, d.Flush())
	ready := make(chan struct{})
	release := make(chan struct{})
	var blocked atomic.Bool
	d.crashHook = func(stage string) {
		if stage == "after-run-sync" && blocked.CompareAndSwap(false, true) {
			close(ready)
			<-release
		}
	}
	ch := make(chan error, 1)
	go func() { ch <- d.Merge(ids(d)) }()
	select {
	case <-ready:
	case <-time.After(3 * time.Second):
		close(release)
		t.Fatal("merge failed to reach barrier")
	}
	var once sync.Once
	resume := func() { once.Do(func() { close(release) }) }
	defer resume()
	absent(t, d, "a")
	must(t, d.Put([]byte("a"), []byte("newer")))
	must(t, d.Flush())
	must(t, d.Put([]byte("b"), []byte("unflushed")))
	resume()
	must(t, <-ch)
	must(t, d.Close())
	d = opened(t, dir, Options{VerifyOnOpen: true})
	value(t, d, "a", "newer")
	value(t, d, "b", "unflushed")
}

func TestConcurrentSnapshotsAndBackground(t *testing.T) { concurrentSnapshots(t, false) }
func TestHeadConcurrentSnapshots(t *testing.T)          { concurrentSnapshots(t, true) }
func concurrentSnapshots(t *testing.T, heads bool) {
	o := Options{NoSync: true, MemTableBytes: 4096, MaxRuns: 6, MaxMergeRuns: 4, MaxReaders: 4,
		BlockBytes: 256, Policy: AdaptiveBinary{BytesPerUnit: 4096}, Background: true}
	if heads {
		o.HeadBytes, o.MaxWALBytes = 65536, 512
		o.ReadOnlyMaps, o.RetireStale, o.RowIndex = true, true, true
		o.Policy = &Deadline{BytesPerUnit: 1024, CarryBase: true}
	}
	dir := t.TempDir()
	d := opened(t, dir, o)
	errCh := make(chan error, 20)
	var wg sync.WaitGroup
	for writer := 0; writer < 3; writer++ {
		a, b := fmt.Sprintf("%d/a", writer), fmt.Sprintf("%d/b", writer)
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < 200; j++ {
				v := []byte(fmt.Sprintf("%06d", j))
				if err := d.Write([]Op{{Key: []byte(a), Value: v}, {Key: []byte(b), Value: v}}); err != nil {
					errCh <- err
					return
				}
			}
		}()
	}
	for reader := 0; reader < 5; reader++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				var vals []string
				err := d.Scan(nil, nil, func(k, v []byte) bool { vals = append(vals, string(v)); return true })
				if err != nil {
					errCh <- err
					return
				}
				if len(vals)%2 != 0 {
					errCh <- errors.New("torn read")
					return
				}
				for j := 0; j < len(vals); j += 2 {
					if vals[j] != vals[j+1] {
						errCh <- fmt.Errorf("batch split: %v", vals)
						return
					}
				}
			}
		}()
	}
	wg.Wait()
	close(errCh)
	for err := range errCh {
		must(t, err)
	}
	must(t, d.Flush())
	must(t, d.Verify())
	s := d.Stats()
	if s.BackgroundError != "" || s.CleanupError != "" || s.Writes != 1200 || s.Scans != 1000 || s.Runs > o.MaxRuns {
		t.Fatal(s)
	}
	must(t, d.Close())
	d = opened(t, dir, Options{VerifyOnOpen: true})
	for i := 0; i < 3; i++ {
		for _, k := range []string{"a", "b"} {
			value(t, d, fmt.Sprintf("%d/%s", i, k), "000199")
		}
	}
}
