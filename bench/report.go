package main

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"hash"
	"io"
	"math/bits"
	"os"
	"path/filepath"
	"sort"
)

const schema = "mskv-bench/v1"

type proc struct{ cpu, reads, writes, rss *uint64 }

func delta(first, last *uint64) *uint64 {
	if first == nil || last == nil || *last < *first {
		return nil
	}
	v := *last - *first
	return &v
}
func quantiles(values []uint64) map[string]any {
	if len(values) == 0 {
		return nil
	}
	count := len(values)
	sort.Slice(values, func(i, j int) bool { return values[i] < values[j] })
	var sum uint64
	var hist [65]uint64
	for _, n := range values {
		sum += n
		hist[bits.Len64(n)]++
	}
	q := func(permille int) uint64 { return values[(count*permille+999)/1000-1] }
	return map[string]any{"count": count, "sum": sum, "min": values[0], "max": values[count-1],
		"p50": q(500), "p95": q(950), "p99": q(990), "p999": q(999), "hist": hist}
}
func writeLen(h hash.Hash, n int) {
	var b [4]byte
	binary.LittleEndian.PutUint32(b[:], uint32(n))
	h.Write(b[:])
}
func writePair(h hash.Hash, k, v []byte) {
	writeLen(h, len(k))
	h.Write(k)
	writeLen(h, len(v))
	h.Write(v)
}
func digest(h hash.Hash) string { return hex.EncodeToString(h.Sum(nil)) }
func directoryBytes(path string) (uint64, error) {
	var total uint64
	err := filepath.WalkDir(path, func(_ string, entry os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if !entry.Type().IsRegular() {
			return nil
		}
		st, e := entry.Info()
		if e != nil {
			return e
		}
		total += uint64(st.Size())
		return nil
	})
	return total, err
}
func checkFresh(path string) error {
	if path == "" {
		return errors.New("a new or empty -db directory is required")
	}
	files, err := os.ReadDir(path)
	if errors.Is(err, os.ErrNotExist) {
		return nil
	}
	if err != nil {
		return err
	}
	if len(files) > 0 {
		return errors.New("refusing to overwrite a nonempty -db directory")
	}
	return nil
}

func apply(d driver, op operation) ([]pair, error) {
	switch op.kind {
	case "write":
		return nil, d.write(op.items)
	case "get":
		return d.get(op.key)
	case "range", "prefix":
		if op.end != nil && bytes.Compare(op.start, op.end) >= 0 {
			return nil, nil
		}
		rows := make([]pair, 0, min(op.limit, 1024))
		err := d.scan(op.start, op.end, op.limit, func(k, v []byte) { rows = append(rows, pair{k, v}) })
		return rows, err
	}
	return nil, errors.New("unsupported operation")
}

func run(c Config, path string) (map[string]any, error) {
	if c.Engine != "oracle" {
		if err := checkFresh(c.Path); err != nil {
			return nil, err
		}
	}
	trace, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer trace.Close()
	result := map[string]any{"schema": schema, "engine": c.Engine, "version": c.version(),
		"durability": "sync-batch", "compression": "none", "options": c.options(),
		"disk_bytes": nil, "reopen_ns": uint64(0)}
	if c.Engine == "oracle" {
		result["durability"] = "oracle"
	}
	if c.WorkingSetMiB != 0 && c.Engine != "oracle" {
		if c.WorkingSetMiB < 32 || c.WorkingSetMiB > 32768 {
			return nil, errors.New("bad working set cap")
		}
		capBytes := uint64(c.WorkingSetMiB) << 20
		if err := workingSetLimit(capBytes); err != nil {
			return nil, fmt.Errorf("process working set limit: %w", err)
		}
		result["hard_working_set_bytes"] = capBytes
	}
	clockSamples := make([]uint64, 2048)
	for i := range clockSamples {
		a := clockNow()
		clockSamples[i] = clockNow() - a
	}
	sort.Slice(clockSamples, func(i, j int) bool { return clockSamples[i] < clockSamples[j] })
	result["clock"] = map[string]any{"source": clockName, "frequency_hz": frequency, "empty_pair_p50_ns": clockSamples[1023], "empty_pair_p99_ns": clockSamples[2027]}
	opened := clockNow()
	db, err := c.open()
	if err != nil {
		return nil, err
	}
	result["open_ns"] = clockNow() - opened
	defer func() {
		if db != nil {
			db.close()
		}
	}()
	raw, reads, state := sha256.New(), sha256.New(), sha256.New()
	rows := bufio.NewScanner(io.TeeReader(trace, raw))
	rows.Buffer(make([]byte, 128<<10), traceLineLimit+1)
	latency := map[string][]uint64{}
	var elapsed, operations, writeItems, writeBytes, readRows uint64
	p0 := sampleProcess()
	started := clockNow()
	var windows []map[string]any
	last := make(map[string]int)
	sample := func() {
		measure := sampleProcess()
		window := map[string]any{
			"through": operations, "elapsed_ns": elapsed, "wall_ns": clockNow() - started,
			"cpu_ns":              delta(p0.cpu, measure.cpu),
			"process_read_bytes":  delta(p0.reads, measure.reads),
			"process_write_bytes": delta(p0.writes, measure.writes),
			"peak_rss_bytes":      measure.rss, "write_bytes": writeBytes, "read_rows": readRows,
		}
		for key, times := range latency {
			if len(times) == last[key] {
				continue
			}
			chunk := append([]uint64(nil), times[last[key]:]...)
			report := quantiles(chunk)
			delete(report, "hist")
			window[key] = report
			last[key] = len(times)
		}
		if local, ok := db.(*local); ok {
			s := local.d.Stats()
			window["compaction"] = map[string]any{"completed": s.Merges, "merge_bytes": s.MergeBytes, "runs": s.Runs, "active": s.Merging, "live_run_bytes": s.LiveRunBytes, "merge_read_bytes": s.MergeReadBytes}
		}
		windows = append(windows, window)
	}
	for rows.Scan() {
		operations++
		op, err := parseOperation(rows.Bytes())
		if err != nil {
			return nil, fmt.Errorf("decode operation %d: %w", operations, err)
		}
		begin := clockNow()
		returned, err := apply(db, op)
		took := clockNow() - begin
		if err != nil {
			return nil, fmt.Errorf("%s at operation %d: %w", op.kind, operations, err)
		}
		elapsed += took
		latency[op.kind] = append(latency[op.kind], took)
		latency["all"] = append(latency["all"], took)
		if op.kind == "write" {
			writeItems += uint64(len(op.items))
			for _, x := range op.items {
				writeBytes += uint64(len(x.Key) + len(x.Value))
			}
		} else {
			readRows += uint64(len(returned))
			writeLen(reads, len(returned))
			for _, x := range returned {
				writePair(reads, x.k, x.v)
			}
		}
		if c.SampleEvery > 0 && operations%uint64(c.SampleEvery) == 0 {
			sample()
		}
	}
	wall := clockNow() - started
	p1 := sampleProcess()
	if c.SampleEvery > 0 {
		if operations%uint64(c.SampleEvery) != 0 {
			sample()
		}
		result["windows"] = windows
	}
	if err = rows.Err(); err != nil {
		return nil, err
	}
	if operations == 0 {
		return nil, errors.New("empty trace")
	}
	result["engine_metrics"] = db.metrics()
	result["wall_ns"] = wall
	result["elapsed_ns"] = elapsed
	result["operations"] = operations
	result["write_items"] = writeItems
	result["write_bytes"] = writeBytes
	result["read_rows"] = readRows
	result["cpu_ns"] = delta(p0.cpu, p1.cpu)
	result["process_read_bytes"] = delta(p0.reads, p1.reads)
	result["process_write_bytes"] = delta(p0.writes, p1.writes)
	result["trace_sha256"] = digest(raw)
	result["reads_sha256"] = digest(reads)
	closeStart := clockNow()
	err = db.close()
	result["close_ns"] = clockNow() - closeStart
	if err != nil {
		return nil, err
	}
	if c.Engine != "oracle" {
		db = nil
		size, err := directoryBytes(c.Path)
		if err != nil {
			return nil, err
		}
		result["disk_bytes"] = size
		reopen := clockNow()
		db, err = c.open()
		if err != nil {
			return nil, err
		}
		result["reopen_ns"] = clockNow() - reopen
	}
	var keys, size uint64
	var previous []byte
	ordered := true
	verify := clockNow()
	err = db.scan(nil, nil, -1, func(k, v []byte) {
		if keys != 0 && bytes.Compare(previous, k) >= 0 {
			ordered = false
		}
		previous = k
		writePair(state, k, v)
		keys++
		size += uint64(len(k) + len(v))
	})
	result["verify_ns"] = clockNow() - verify
	if err != nil {
		return nil, err
	}
	if !ordered {
		return nil, errors.New("final scan did not strictly increase")
	}
	result["state_sha256"] = digest(state)
	result["state_keys"] = keys
	result["state_bytes"] = size
	if c.Engine != "oracle" {
		if err = db.close(); err != nil {
			return nil, err
		}
	}
	db = nil
	result["peak_rss_bytes"] = sampleProcess().rss
	stats := map[string]any{}
	for name, samples := range latency {
		stats[name] = quantiles(samples)
	}
	result["latency_ns"] = stats
	return result, nil
}

var sameFields = []string{"schema", "trace_sha256", "reads_sha256", "state_sha256", "operations", "write_items", "write_bytes", "read_rows", "state_keys", "state_bytes"}

func compare(paths []string) (map[string]any, error) {
	if len(paths) < 2 {
		return nil, errors.New("pass the oracle and at least one disk report")
	}
	var ref map[string]any
	engines := []string{}
	for i, path := range paths {
		p, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		var row map[string]any
		dec := json.NewDecoder(bytes.NewReader(p))
		dec.UseNumber()
		if err = dec.Decode(&row); err != nil {
			return nil, err
		}
		if row["schema"] != schema {
			return nil, fmt.Errorf("%s: incompatible schema", path)
		}
		engine, ok := row["engine"].(string)
		if !ok || (i == 0 && engine != "oracle") || (i > 0 && (engine == "oracle" || row["durability"] != "sync-batch" || row["compression"] != "none")) {
			return nil, fmt.Errorf("%s: expected oracle first and synchronous uncompressed engines after it", path)
		}
		engines = append(engines, engine)
		if i == 0 {
			ref = row
		}
		for _, k := range sameFields {
			v, ok := row[k]
			if !ok || v == nil || fmt.Sprint(v) != fmt.Sprint(ref[k]) {
				return nil, fmt.Errorf("%s: %s mismatch, got %v want %v", path, k, v, ref[k])
			}
		}
	}
	out := map[string]any{"engines": engines, "matched": true}
	for _, k := range sameFields {
		out[k] = ref[k]
	}
	return out, nil
}
