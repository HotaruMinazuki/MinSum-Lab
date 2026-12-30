package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/rand"
	"os"
	"path/filepath"

	kv "minsumkv"
)

// Operate only on a fresh private copy of a closed benchmark snapshot.
// Copy time and file-cache warming are deliberately outside measurement.
func copyTrial(source, dest string) error {
	if source == "" || dest == "" {
		return errors.New("source and fresh destination required")
	}
	entries, err := os.ReadDir(source)
	if err != nil {
		return err
	}
	if len(entries) == 0 {
		return errors.New("empty snapshot")
	}
	if err = os.Mkdir(dest, 0700); err != nil {
		return err
	}
	for _, e := range entries {
		if !e.Type().IsRegular() {
			return fmt.Errorf("unexpected snapshot entry %q", e.Name())
		}
		f, err := os.Open(filepath.Join(source, e.Name()))
		if err != nil {
			return err
		}
		target, err := os.OpenFile(filepath.Join(dest, e.Name()), os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
		if err != nil {
			f.Close()
			return err
		}
		_, err = io.Copy(target, f)
		if err = errors.Join(err, target.Sync(), target.Close(), f.Close()); err != nil {
			return err
		}
	}
	return nil
}

func probeTrial(d *kv.DB, n int) (map[string]any, error) {
	times := make([]uint64, 0, n)
	h := sha256.New()
	misses := 0
	s := d.Stats()
	for _, id := range rand.New(rand.NewSource(20261230)).Perm(n) {
		var k [9]byte
		k[0] = byte(id % 16)
		binary.BigEndian.PutUint64(k[1:], uint64(id))
		start := clockNow()
		v, err := d.Get(k[:])
		times = append(times, clockNow()-start)
		if errors.Is(err, kv.ErrNotFound) {
			misses++
			writeLen(h, 0)
			continue
		}
		if err != nil {
			return nil, err
		}
		writeLen(h, 1)
		writePair(h, k[:], v)
	}
	after := d.Stats()
	get := quantiles(times)
	state := sha256.New()
	var prev []byte
	sorted := true
	seen := 0
	start := clockNow()
	err := d.Scan(nil, nil, func(k, v []byte) bool {
		if seen > 0 && bytes.Compare(prev, k) >= 0 {
			sorted = false
			return false
		}
		writePair(state, k, v)
		prev = k
		seen++
		return true
	})
	scan := clockNow() - start
	if err != nil {
		return nil, err
	}
	if !sorted || seen+misses != n {
		return nil, errors.New("expected sorted consecutive generated key domain")
	}
	return map[string]any{
		"runs": s.Runs, "live_run_bytes": s.LiveRunBytes, "wal_bytes": s.WALSize,
		"probes": after.PointProbes - s.PointProbes, "misses": misses, "get_ns": get,
		"scan_with_digest_ns": scan, "state_keys": seen, "state_sha256": digest(state), "gets_sha256": digest(h),
	}, nil
}

func settle(source, dest, expected string, n int) (map[string]any, error) {
	if len(expected) != 64 || n < 1 || n > 1<<22 {
		return nil, errors.New("state digest and bounded key domain required")
	}
	if err := copyTrial(source, dest); err != nil {
		return nil, err
	}
	// Use identical read options and no scheduling hints for all snapshots.
	opts := kv.Options{MemTableBytes: 4 << 20, BlockBytes: 32 << 10, CacheBytes: 8 << 20, ReadOnlyMaps: true,
		RowIndex: true, FilterBitsPerKey: 12, MeterPointReads: true, HeadBytes: (8 << 20) / 3,
		MaxRuns: 32, MaxMergeRuns: 8, MaxTempBytes: 1 << 30, DropTombstonesOnFullMerge: true}
	d, err := kv.Open(dest, opts)
	if err != nil {
		return nil, err
	}
	defer func() {
		if d != nil {
			d.Close()
		}
	}()
	a, err := probeTrial(d, n)
	if err != nil {
		return nil, err
	}
	if a["state_sha256"] != expected {
		return nil, errors.New("pre-drain digest mismatch")
	}
	p := sampleProcess()
	start := clockNow()
	if err = d.Flush(); err != nil {
		return nil, err
	}
	for {
		runs := d.Runs()
		if len(runs) < 2 {
			break
		}
		ids := make([]uint64, min(len(runs), opts.MaxMergeRuns))
		for i := range ids {
			ids[i] = runs[i].ID
		}
		if err = d.Merge(ids); err != nil {
			return nil, err
		}
	}
	drain := clockNow() - start
	finish := sampleProcess()
	s := d.Stats()
	if err = d.Close(); err != nil {
		return nil, err
	}
	d = nil
	d, err = kv.Open(dest, opts)
	if err != nil {
		return nil, err
	}
	b, err := probeTrial(d, n)
	if err != nil {
		return nil, err
	}
	if b["state_sha256"] != expected || a["gets_sha256"] != b["gets_sha256"] || s.Runs > 1 || s.MemBytes != 0 {
		return nil, errors.New("post-drain invariants")
	}
	if err = d.Close(); err != nil {
		return nil, err
	}
	d = nil
	return map[string]any{
		"schema": "mskv-drain/v1", "before": a, "after": b, "drain_ns": drain,
		"drain_cpu_ns": delta(p.cpu, finish.cpu), "drain_process_write_bytes": delta(p.writes, finish.writes),
		"drain_flush_bytes": s.FlushBytes, "drain_merge_bytes": s.MergeBytes, "drain_merge_input": s.MergeReadBytes,
		"drain_merges": s.Merges, "peak_rss_bytes": sampleProcess().rss,
	}, nil
}

func settleCommand(args []string) error {
	flags := flag.NewFlagSet("settle", flag.ContinueOnError)
	source := flags.String("source", "", "closed snapshot from a generated benchmark")
	dest := flags.String("copy", "", "new destination for snapshot copy")
	expected := flags.String("expected", "", "oracle state digest")
	n := flags.Int("keys", 0, "size of generated domain")
	capMiB := flags.Int("ws-mib", 0, "process working set limit in MiB")
	out := flags.String("out", "", "new report path")
	if err := flags.Parse(args); err != nil {
		return err
	}
	if flags.NArg() != 0 || *capMiB < 0 || *capMiB > 32768 {
		return errors.New("bad settlement arguments")
	}
	if *capMiB > 0 {
		if err := workingSetLimit(uint64(*capMiB) << 20); err != nil {
			return err
		}
	}
	result, err := settle(*source, *dest, *expected, *n)
	if err != nil {
		return err
	}
	result["hard_working_set_bytes"] = uint64(*capMiB) << 20
	return emit(*out, result)
}
