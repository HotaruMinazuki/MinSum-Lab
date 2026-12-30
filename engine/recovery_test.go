package kv

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"
)

func TestCrashChild(t *testing.T) {
	if os.Getenv("MSKV_TEST_SUBPROCESS") != "1" {
		t.Skip("only started by TestProcessRecovery")
	}
	dir, stage := os.Getenv("MSKV_TEST_DIRECTORY"), os.Getenv("MSKV_TEST_STAGE")
	d, err := Open(dir, Options{MaxWALBytes: 100, ReadOnlyMaps: os.Getenv("MSKV_TEST_VIEWS") == "1", FilterBitsPerKey: 12})
	must(t, err)
	must(t, d.Write([]Op{{Key: []byte("a"), Value: []byte("old")}, {Key: []byte("keep"), Value: []byte("ok")}}))
	choice := strings.SplitN(stage, "/", 2)
	if len(choice) != 2 {
		t.Fatal("bad subprocess state")
	}
	hook := func(s string) {
		if s == choice[1] {
			os.Exit(88)
		}
	}
	if choice[0] != "auto" {
		must(t, d.Flush())
	}
	if choice[0] == "write" || choice[0] == "auto" {
		d.crashHook = hook
	}
	must(t, d.Write([]Op{{Key: []byte("a"), Delete: true}, {Key: []byte("b"), Value: []byte("new")}}))
	if choice[0] == "flush" {
		d.crashHook = hook
	}
	must(t, d.Flush())
	if choice[0] == "merge" {
		d.crashHook = hook
	}
	must(t, d.Merge(ids(d)))
	t.Fatal("crash point not reached")
}

func TestProcessRecovery(t *testing.T) {
	for _, stage := range []string{
		"write/after-wal-append", "write/after-wal-sync",
		"auto/after-run-sync", "auto/before-manifest", "auto/after-manifest",
		"auto/before-wal-truncate", "auto/after-wal-truncate",
		"flush/after-run-sync", "flush/before-manifest", "flush/after-manifest",
		"flush/before-wal-truncate", "flush/after-wal-truncate",
		"merge/after-run-sync", "merge/before-manifest", "merge/after-manifest", "merge/before-retire",
	} {
		t.Run(stage, func(t *testing.T) {
			dir := t.TempDir()
			ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestCrashChild$")
			cmd.Env = append(os.Environ(), "MSKV_TEST_SUBPROCESS=1", "MSKV_TEST_DIRECTORY="+dir, "MSKV_TEST_STAGE="+stage)
			out, err := cmd.CombinedOutput()
			var exit *exec.ExitError
			if !errors.As(err, &exit) || exit.ExitCode() != 88 {
				t.Fatalf("child exit: %v, %s", err, out)
			}
			d := opened(t, dir, Options{VerifyOnOpen: true})
			expect := []string{"b", "new", "keep", "ok"}
			if strings.HasPrefix(stage, "auto/") {
				expect = []string{"a", "old", "keep", "ok"}
			}
			got := pairs(t, d, nil, nil)
			preSync := stage == "write/after-wal-append"
			if !reflect.DeepEqual(got, expect) && !(preSync && reflect.DeepEqual(got, []string{"a", "old", "keep", "ok"})) {
				t.Fatalf("bad recovered snapshot %v", got)
			}
			entries, err := os.ReadDir(dir)
			must(t, err)
			if len(entries) != 2*len(d.Runs())+3 {
				t.Fatalf("orphan files: %v", entries)
			}
			must(t, d.Put([]byte("c"), []byte("after")))
			must(t, d.Flush())
			must(t, d.Close())
			d = opened(t, dir, Options{VerifyOnOpen: true})
			value(t, d, "c", "after")
			value(t, d, "keep", "ok")
		})
	}
}

func TestTruncatedWALAtEveryByte(t *testing.T) {
	dir := t.TempDir()
	d := opened(t, dir, Options{})
	must(t, d.Put([]byte("a"), []byte("v1")))
	boundary := d.Stats().WALSize
	must(t, d.Write([]Op{{Key: []byte("a"), Value: []byte("v2")}, {Key: []byte("b"), Value: []byte("v3")}}))
	must(t, d.Close())
	path := filepath.Join(dir, walName)
	wal, err := os.ReadFile(path)
	must(t, err)
	for cut := int(boundary); cut < len(wal); cut++ {
		must(t, os.WriteFile(path, wal[:cut], 0600))
		db, err := Open(dir, Options{})
		must(t, err)
		got := pairs(t, db, nil, nil)
		stats := db.Stats()
		must(t, db.Close())
		if !reflect.DeepEqual(got, []string{"a", "v1"}) || stats.TruncatedTailBytes != uint64(cut)-uint64(boundary) {
			t.Fatalf("wrong WAL prefix at %d: %v %+v", cut, got, stats)
		}
	}
	must(t, os.WriteFile(path, wal, 0600))
	d = opened(t, dir, Options{})
	value(t, d, "a", "v2")
	value(t, d, "b", "v3")
	t.Logf("independent torn-frame cuts=%d", len(wal)-int(boundary))
}

func TestCorruptionIsNotSilentlyRolledBack(t *testing.T) {
	for _, kind := range []string{"wal", "manifest", "data", "index"} {
		t.Run(kind, func(t *testing.T) {
			dir := t.TempDir()
			d := opened(t, dir, Options{})
			must(t, d.Put([]byte("k"), []byte("v")))
			if kind != "wal" {
				must(t, d.Flush())
			}
			must(t, d.Close())
			name := map[string]string{"wal": walName, "manifest": manifestName(2), "data": runName(1, "sst"), "index": runName(1, "idx")}[kind]
			path := filepath.Join(dir, name)
			p, err := os.ReadFile(path)
			must(t, err)
			p[len(p)-1] ^= 0x01
			must(t, os.WriteFile(path, p, 0600))
			bad, err := Open(dir, Options{VerifyOnOpen: true})
			if bad != nil {
				bad.Close()
				t.Fatal("opened corrupted DB")
			}
			wantErr(t, err, ErrCorrupt)
		})
	}
}

func TestManifestRejectionAndUnknownFiles(t *testing.T) {
	dir := t.TempDir()
	user := filepath.Join(dir, "unrelated")
	must(t, os.WriteFile(user, []byte("untouched"), 0600))
	db, err := Open(dir, Options{})
	if db != nil {
		db.Close()
	}
	wantErr(t, err, ErrInvalid)
	b, err := os.ReadFile(user)
	must(t, err)
	if string(b) != "untouched" {
		t.Fatal("unexpected modification")
	}
}

func TestFuzzSafeDecoderBoundaries(t *testing.T) {
	// Deterministic malformed lengths including very large unsigned widths.
	for _, k := range []uint32{0, 1, 1000, ^uint32(0)} {
		for _, v := range []uint32{0, 1, 1000, ^uint32(0)} {
			p := make([]byte, recordHeader)
			order.PutUint32(p[16:], k)
			order.PutUint32(p[20:], v)
			_, _, err := decodeRecord(p)
			if err == nil {
				t.Fatal(fmt.Sprintf("invalid record %d %d", k, v))
			}
		}
	}
}
