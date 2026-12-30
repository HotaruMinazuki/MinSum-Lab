//go:build nativebench && windows && amd64 && cgo

package main

import (
	"path/filepath"
	"testing"
)

func TestNativeDrivers(t *testing.T) {
	for _, profile := range []string{"edge", "mixed", "rotating", "shifting", "scan"} {
		t.Run(profile, func(t *testing.T) {
			dir := t.TempDir()
			path := "testdata/edge.jsonl"
			if profile != "edge" {
				path = filepath.Join(dir, "trace")
				g := Generator{Path: path, Keys: 1536, Ops: 1184, Batch: 12, ValueBytes: 96, Limit: 15, Seed: 20261230, Profile: profile}
				if err := g.generate(); err != nil {
					t.Fatal(err)
				}
			}
			var reports []string
			for _, engine := range []string{"oracle", "rocks-native", "lmdb-native"} {
				c := testConfig(engine, dir)
				c.MapMiB = 32
				r, err := run(c, path)
				if err != nil {
					t.Fatalf("%s: %v", engine, err)
				}
				if engine != "oracle" {
					m := r["engine_metrics"].(map[string]any)
					if _, ok := m["library"]; !ok {
						t.Fatal("unknown library", engine)
					}
					if engine == "rocks-native" && m["rocksdb.wal.bytes"] == nil {
						t.Fatal("missing WAL statistics")
					}
					t.Logf("%s %s", engine, m["library"])
				}
				out := filepath.Join(dir, engine+".json")
				if err := emit(out, r); err != nil {
					t.Fatal(err)
				}
				reports = append(reports, out)
			}
			if _, err := compare(reports); err != nil {
				t.Fatal(err)
			}
		})
	}
}
