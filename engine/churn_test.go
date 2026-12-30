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

func churnInputs(t *testing.T, d *DB) []uint64 {
	t.Helper()
	for _, writes := range [][]Op{
		{{Key: []byte("a"), Value: []byte("old")}, {Key: []byte("t"), Value: []byte("v1")},
			{Key: []byte("b"), Value: []byte("old")}, {Key: []byte("k"), Value: []byte("keep")}},
		{{Key: []byte("a"), Delete: true}, {Key: []byte("b"), Value: []byte("newer")}, {Key: []byte("x"), Value: []byte("also")}},
		{{Key: []byte("a"), Value: []byte("now")}, {Key: []byte("t"), Delete: true}, {Key: []byte("b"), Value: []byte("brief"), TTL: time.Second}},
	} {
		must(t, d.Write(writes))
		must(t, d.Flush())
	}
	if len(d.Runs()) != 3 {
		t.Fatal(d.Runs())
	}
	return ids(d)[:2]
}

func TestShadowedMerge(t *testing.T) {
	for _, enabled := range []bool{false, true} {
		for _, mapped := range []bool{false, true} {
			t.Run(fmt.Sprintf("skip=%v/mapped=%v", enabled, mapped), func(t *testing.T) {
				dir := t.TempDir()
				now := time.Unix(300, 0)
				o := Options{HeadBytes: 16384, SkipShadowed: enabled, RetireStale: true, ReadOnlyMaps: mapped, RowIndex: mapped, VerifyOnOpen: true, Clock: func() time.Time { return now }}
				d := opened(t, dir, o)
				selected := churnInputs(t, d)
				must(t, d.Merge(selected))
				stats := d.Stats()
				if enabled {
					if stats.ShadowedRows != 3 || stats.ShadowedBytes != 10 || stats.DiscardedVersions != 5 || d.Runs()[1].Records != 2 {
						t.Fatal(stats, d.Runs())
					}
				} else if stats.ShadowedRows != 0 || d.Runs()[1].Records != 5 {
					t.Fatal(stats, d.Runs())
				}
				value(t, d, "a", "now")
				value(t, d, "b", "brief")
				absent(t, d, "t")
				now = now.Add(time.Second)
				absent(t, d, "b")
				must(t, d.Close())
				d = opened(t, dir, o)
				if got := pairs(t, d, nil, nil); !reflect.DeepEqual(got, []string{"a", "now", "k", "keep", "x", "also"}) {
					t.Fatal(got)
				}
				must(t, d.Merge(ids(d)))
				absent(t, d, "b")
				absent(t, d, "t")
				must(t, d.Verify())
			})
		}
	}
}

func TestShadowConcurrency(t *testing.T) {
	dir := t.TempDir()
	o := Options{HeadBytes: 4096, SkipShadowed: true, RetireStale: true, ReadOnlyMaps: true, RowIndex: true, VerifyOnOpen: true}
	d := opened(t, dir, o)
	selected := churnInputs(t, d)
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
	done := make(chan error, 1)
	go func() { done <- d.Merge(selected) }()
	select {
	case <-started:
	case <-time.After(10 * time.Second):
		t.Fatal("merge did not pause")
	}
	// The later flush would reclaim the complete witness if it acquired
	// maintenance. It must instead keep it and defer reclamation.
	for _, k := range []string{"a", "t", "b"} {
		must(t, d.Delete([]byte(k)))
	}
	must(t, d.Flush())
	if s := d.Stats(); s.HeadDeferrals != 1 || s.Runs != 4 {
		t.Fatal(s)
	}
	resume()
	must(t, <-done)
	if s := d.Stats(); s.ShadowedRows != 3 || s.Runs != 3 {
		t.Fatal(s)
	}
	must(t, d.Put([]byte("k"), []byte("again")))
	must(t, d.Flush())
	if s := d.Stats(); s.ReclaimedRuns != 1 {
		t.Fatal(s)
	}
	must(t, d.Close())
	d = opened(t, dir, o)
	if got := pairs(t, d, nil, nil); !reflect.DeepEqual(got, []string{"k", "again", "x", "also"}) {
		t.Fatal(got)
	}
}

func TestShadowAbstains(t *testing.T) {
	for _, o := range []Options{{SkipShadowed: true}, {HoldRecent: true}} {
		_, err := Open(t.TempDir(), o)
		wantErr(t, err, ErrInvalid)
	}
	d := opened(t, t.TempDir(), Options{HeadBytes: 16384, SkipShadowed: true, NoSync: true})
	for _, k := range []string{"x", "y"} {
		must(t, d.Put([]byte(k), []byte("one")))
		must(t, d.Flush())
	}
	must(t, d.Delete([]byte("x")))
	must(t, d.Merge(ids(d)))
	if s := d.Stats(); s.ShadowedRows != 0 || d.Runs()[0].Records != 2 {
		t.Fatal(s)
	}
	must(t, d.Flush())
	d.mu.Lock()
	drop := d.obsolete(record{key: "x", seq: 1}, nil)
	d.mu.Unlock()
	if drop || d.Stats().ShadowLockMisses != 1 {
		t.Fatal("lookup under contention")
	}
	must(t, d.Merge(ids(d)))
	absent(t, d, "x")
	must(t, d.Verify())
}

func TestChurnWindows(t *testing.T) {
	var picks []uint64
	policy := PolicyFunc(func(s Snapshot) []uint64 {
		picks = nil
		for _, r := range s.Runs {
			picks = append(picks, r.ID)
		}
		return nil
	})
	d := opened(t, t.TempDir(), Options{HeadBytes: 16384, RetireStale: true, HoldRecent: true,
		ProtectBase: true, SkipShadowed: true, Policy: policy})
	must(t, d.Put([]byte("base"), bytes.Repeat([]byte("c"), 2300)))
	must(t, d.Flush())
	base := ids(d)[0]
	hot := func(key string) {
		for i := 0; i < 3; i++ {
			must(t, d.Put([]byte(key), bytes.Repeat([]byte("h"), 400)))
		}
		must(t, d.Flush())
		_, e := d.CompactOnce(context.Background())
		must(t, e)
	}
	hot("hot")
	s := d.Stats()
	if s.HeldRun == 0 || s.GuardedRun != base || s.GuardBytesLeft == 0 || len(picks) != 0 || len(d.Runs()) != 2 {
		t.Fatal(s, picks)
	}
	value(t, d, "base", string(bytes.Repeat([]byte("c"), 2300)))
	for i := 0; i < 10 && d.Stats().GuardedRun != 0; i++ {
		hot("hot")
	}
	if s := d.Stats(); s.GuardedRun != 0 || s.BaseReleases != 1 || s.ReclaimedRuns == 0 || len(picks) != 1 || picks[0] != base {
		t.Fatal(s, picks)
	}
	hot("hot")
	if s := d.Stats(); s.BaseHolds != 1 || s.GuardedRun != 0 {
		t.Fatal("same window renewed", s)
	}
	must(t, d.Put([]byte("cold"), []byte("once")))
	must(t, d.Flush())
	_, e := d.CompactOnce(context.Background())
	must(t, e)
	if !reflect.DeepEqual(picks, ids(d)) {
		t.Fatal(picks, d.Runs())
	}
	hot("hot2")
	if s := d.Stats(); s.BaseHolds != 2 || s.GuardedRun == 0 {
		t.Fatal(s)
	}
	must(t, d.Merge(ids(d)))
	if s := d.Stats(); s.GuardedRun != 0 || s.HeldRun != 0 || s.Runs != 1 {
		t.Fatal(s)
	}
	must(t, d.Verify())
}

func TestChurnPressure(t *testing.T) {
	d := opened(t, t.TempDir(), Options{HeadBytes: 16384, HoldRecent: true, ProtectBase: true, SkipShadowed: true, MaxRuns: 2})
	must(t, d.Put([]byte("base"), bytes.Repeat([]byte("x"), 8192)))
	must(t, d.Flush())
	for i := 0; i < 10; i++ {
		k := []byte(fmt.Sprint(i))
		must(t, d.Write([]Op{{Key: k}, {Key: k, Value: k}}))
		must(t, d.Flush())
	}
	if s := d.Stats(); s.ForcedMerges != 9 || s.Runs != 2 {
		t.Fatal(s)
	}
	for i := 0; i < 10; i++ {
		value(t, d, fmt.Sprint(i), fmt.Sprint(i))
	}
	must(t, d.Verify())
}

func TestShadowCrashChild(t *testing.T) {
	if os.Getenv("MSKV_SHADOW_CHILD") != "1" {
		t.Skip("child only")
	}
	dir, stage := os.Getenv("MSKV_SHADOW_DIR"), os.Getenv("MSKV_SHADOW_STAGE")
	d, err := Open(dir, Options{HeadBytes: 16384, SkipShadowed: true, RetireStale: true, ReadOnlyMaps: true, RowIndex: true, Clock: func() time.Time { return time.Unix(300, 0) }})
	must(t, err)
	chosen := churnInputs(t, d)
	d.crashHook = func(where string) {
		if stage == where {
			os.Exit(88)
		}
	}
	must(t, d.Merge(chosen))
	t.Fatal("stage not reached")
}

func TestShadowRecovery(t *testing.T) {
	for _, stage := range []string{"after-run-sync", "before-manifest", "after-manifest", "before-retire"} {
		t.Run(stage, func(t *testing.T) {
			dir := t.TempDir()
			ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestShadowCrashChild$")
			cmd.Env = append(os.Environ(), "MSKV_SHADOW_CHILD=1", "MSKV_SHADOW_DIR="+dir, "MSKV_SHADOW_STAGE="+stage)
			out, err := cmd.CombinedOutput()
			var exit *exec.ExitError
			if !errors.As(err, &exit) || exit.ExitCode() != 88 {
				t.Fatalf("exit %v %q", err, out)
			}
			d := opened(t, dir, Options{VerifyOnOpen: true, Clock: func() time.Time { return time.Unix(305, 0) }})
			if got := pairs(t, d, nil, nil); !reflect.DeepEqual(got, []string{"a", "now", "k", "keep", "x", "also"}) {
				t.Fatal(got)
			}
			must(t, d.Merge(ids(d)))
			absent(t, d, "t")
			absent(t, d, "b")
		})
	}
}
