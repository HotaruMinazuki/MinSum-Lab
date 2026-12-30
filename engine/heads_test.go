package kv

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"reflect"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func TestHeadReclamation(t *testing.T) {
	for _, mapped := range []bool{false, true} {
		for _, retire := range []bool{false, true} {
			t.Run(fmt.Sprintf("mapped=%t/retire=%t", mapped, retire), func(t *testing.T) {
				dir := t.TempDir()
				now := time.Unix(500, 0)
				o := Options{CacheBytes: 128 << 10, HeadBytes: 64 << 10, RetireStale: retire, BlockBytes: 192, ReadOnlyMaps: mapped, FilterBitsPerKey: 12, VerifyOnOpen: true, Clock: func() time.Time { return now }}
				d := opened(t, dir, o)
				key := func(i int) []byte {
					return []byte(fmt.Sprintf("equal-separator-prefix-for-many-tiny-disk-blocks/%03d", i))
				}
				for i := 0; i < 120; i++ {
					must(t, d.Put(key(i), []byte(fmt.Sprint(i))))
				}
				must(t, d.Put(nil, []byte("empty")))
				must(t, d.Flush())
				first := ids(d)[0]
				original := d.Stats().LiveRunBytes
				value(t, d, "", "empty")
				for i := 0; i < 120; i++ {
					value(t, d, string(key(i)), fmt.Sprint(i))
				}
				if d.Stats().HeadReads != 121 || d.Stats().PointBlocks != 121 {
					t.Fatal(d.Stats())
				}
				// Two separate partial covering flushes. The first alone must not retire the run.
				for i := 0; i < 120; i += 2 {
					must(t, d.Delete(key(i)))
				}
				must(t, d.Flush())
				if s := d.Stats(); s.ReclaimedRuns != 0 || s.Runs != 2 {
					t.Fatal(s)
				}
				value(t, d, string(key(119)), "119")
				for i := 1; i < 120; i += 2 {
					must(t, d.PutTTL(key(i), []byte("short"), time.Second))
				}
				must(t, d.Write([]Op{{Key: nil, Delete: true}, {Key: nil, Value: []byte("new")}}))
				must(t, d.Flush())
				s := d.Stats()
				if retire {
					if s.ReclaimedRuns != 1 || s.ReclaimedRows != 121 || s.ReclaimedBytes != original || s.Runs != 2 || s.MergeReadBytes != 0 {
						t.Fatal(s)
					}
					if _, err := os.Stat(d.file(runName(first, "sst"))); !errors.Is(err, os.ErrNotExist) {
						t.Fatal(err)
					}
				} else if s.ReclaimedRuns != 0 || s.Runs != 3 {
					t.Fatal(s)
				}
				if s.HeadPeakBytes > o.HeadBytes || s.CacheBytes > o.CacheBytes || s.HeadKeys != 121 || s.HeadRuns != 2 {
					t.Fatal(s)
				}
				value(t, d, "", "new")
				value(t, d, string(key(119)), "short")
				now = now.Add(time.Second)
				for i := 0; i < 120; i++ {
					absent(t, d, string(key(i)))
				}
				must(t, d.Verify())
				must(t, d.Close())
				d = opened(t, dir, o)
				if d.Stats().HeadKeys != 0 {
					t.Fatal("hints survived reopen")
				}
				if got := pairs(t, d, nil, nil); !reflect.DeepEqual(got, []string{"", "new"}) {
					t.Fatal(got)
				}
				must(t, d.Merge(ids(d)))
				must(t, d.Verify())
				absent(t, d, string(key(119)))
				value(t, d, "", "new")
			})
		}
	}
}

func TestHeadAdmissionAndEviction(t *testing.T) {
	for _, o := range []Options{{HeadBytes: -1}, {CacheBytes: -1, HeadBytes: 1}, {HeadBytes: 4097, CacheBytes: 4096}, {RetireStale: true}} {
		if _, err := Open(t.TempDir(), o); !errors.Is(err, ErrInvalid) {
			t.Fatal(err)
		}
	}
	o := Options{HeadBytes: 720, CacheBytes: 4096, RetireStale: true}
	d := opened(t, t.TempDir(), o)
	put := func(k, v string) { must(t, d.Put([]byte(k), []byte(v))) }
	put("x", "old")
	put("a", "a")
	must(t, d.Flush())
	put("x", "new")
	must(t, d.Flush())
	if s := d.Stats(); s.HeadEvictions != 1 || s.ReclaimedRuns != 0 || s.HeadKeys != 1 {
		t.Fatal(s)
	}
	value(t, d, "a", "a")
	value(t, d, "x", "new")
	// The over-budget flush removes the former hint, but keeps its newer marker.
	must(t, d.Delete([]byte("x")))
	for i := 0; i < 7; i++ {
		put(fmt.Sprint(i), "big")
	}
	must(t, d.Flush())
	if s := d.Stats(); s.HeadSkips != 1 || s.ReclaimedRuns != 1 || s.HeadKeys != 0 || s.Runs != 2 {
		t.Fatal(s)
	}
	absent(t, d, "x")
	value(t, d, "a", "a")
	put("x", "newest")
	must(t, d.Flush())
	all := ids(d)
	must(t, d.Merge([]uint64{all[0], all[2]}))
	if d.Stats().HeadKeys != 0 {
		t.Fatal(d.Stats())
	}
	value(t, d, "x", "newest")
	value(t, d, "a", "a")
	must(t, d.Verify())
}

func TestHeadPinnedAndLookupValidation(t *testing.T) {
	d := opened(t, t.TempDir(), Options{HeadBytes: 65536, RetireStale: true, ReadOnlyMaps: true})
	for _, s := range []string{"a", "b"} {
		must(t, d.Put([]byte(s), []byte("v1")))
		must(t, d.Flush())
	}
	started, release := make(chan struct{}), make(chan struct{})
	var once sync.Once
	resume := func() { once.Do(func() { close(release) }) }
	defer resume()
	var paused atomic.Bool
	d.crashHook = func(stage string) {
		if stage == "after-run-sync" && paused.CompareAndSwap(false, true) {
			close(started)
			<-release
		}
	}
	ch := make(chan error, 1)
	go func() { ch <- d.Merge(ids(d)) }()
	select {
	case <-started:
	case <-time.After(5 * time.Second):
		t.Fatal("failed to pause merge")
	}
	must(t, d.Delete([]byte("a")))
	must(t, d.Put([]byte("b"), []byte("v2")))
	must(t, d.Flush())
	s := d.Stats()
	if s.Runs != 3 || s.HeadDeferrals != 2 || s.ReclaimedRuns != 0 {
		t.Fatal(s)
	}
	absent(t, d, "a")
	value(t, d, "b", "v2")
	resume()
	must(t, <-ch)
	value(t, d, "b", "v2")
	absent(t, d, "a")
	if d.Stats().HeadKeys != 2 {
		t.Fatal(d.Stats())
	}
	// A corrupted volatile hint may not return a different key or sequence.
	good := d.heads.current["b"]
	bad := good
	bad.seq++
	d.heads.current["b"] = bad
	_, err := d.Get([]byte("b"))
	wantErr(t, err, ErrCorrupt)
	d.heads.current["b"] = d.heads.current["a"]
	_, err = d.Get([]byte("b"))
	wantErr(t, err, ErrCorrupt)
	d.heads.current["b"] = good
	must(t, d.Verify())
}

func TestHeadRecoveryChild(t *testing.T) {
	if os.Getenv("MSKV_HEAD_CHILD") != "1" {
		t.Skip("child only")
	}
	dir, stage := os.Getenv("MSKV_HEAD_DIR"), os.Getenv("MSKV_HEAD_STAGE")
	d, err := Open(dir, Options{HeadBytes: 65536, RetireStale: true, ReadOnlyMaps: true})
	must(t, err)
	must(t, d.Put([]byte("a"), []byte("stale")))
	must(t, d.Put([]byte("b"), []byte("old")))
	must(t, d.Flush())
	must(t, d.Write([]Op{{Key: []byte("a"), Delete: true}, {Key: []byte("b"), Value: []byte("new")}}))
	d.crashHook = func(where string) {
		if stage == where {
			os.Exit(88)
		}
	}
	must(t, d.Flush())
	t.Fatal("did not exit at requested stage")
}

func TestHeadRecovery(t *testing.T) {
	for _, stage := range []string{"after-run-sync", "before-manifest", "after-manifest", "before-reclaim", "after-reclaim", "before-wal-truncate", "after-wal-truncate"} {
		t.Run(stage, func(t *testing.T) {
			dir := t.TempDir()
			ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestHeadRecoveryChild$")
			cmd.Env = append(os.Environ(), "MSKV_HEAD_CHILD=1", "MSKV_HEAD_DIR="+dir, "MSKV_HEAD_STAGE="+stage)
			out, err := cmd.CombinedOutput()
			var exit *exec.ExitError
			if !errors.As(err, &exit) || exit.ExitCode() != 88 {
				t.Fatalf("exit: %v, %s", err, out)
			}
			o := Options{HeadBytes: 65536, RetireStale: true, VerifyOnOpen: true}
			d := opened(t, dir, o)
			value(t, d, "b", "new")
			absent(t, d, "a")
			entries, err := os.ReadDir(dir)
			must(t, err)
			if len(entries) != 2*len(d.Runs())+3 {
				t.Fatal(entries)
			}
			must(t, d.Put([]byte("a"), bytes.Repeat([]byte("z"), 100)))
			must(t, d.Flush())
			must(t, d.Close())
			d = opened(t, dir, o)
			value(t, d, "a", string(bytes.Repeat([]byte("z"), 100)))
			value(t, d, "b", "new")
		})
	}
}
