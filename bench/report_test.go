package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

func testConfig(engine, root string) Config {
	return Config{Engine: engine, Path: filepath.Join(root, engine+"-db"),
		Policy: "adaptive", MemBytes: 65536, CacheBytes: 131072, BlockBytes: 4096,
		MaxRuns: 4, FanIn: 4, UnitBytes: 8192, TempBytes: 1 << 24}
}

func TestProtocolGolden(t *testing.T) {
	root := t.TempDir()
	var reports []string
	for _, engine := range []string{"oracle", "mskv", "pebble"} {
		c := testConfig(engine, root)
		r, err := run(c, "testdata/edge.jsonl")
		if err != nil {
			t.Fatalf("%s: %v", engine, err)
		}
		if r["reads_sha256"] != "45a5e2308a3ec9277dd9709e2782fd3e5672afd57efa021cc84147b2cc494262" ||
			r["state_sha256"] != "f41e370a2b10a3093258f60dce11e8904450c0f39b46dab1de75a5531dc0370c" ||
			r["state_keys"] != uint64(5) || r["operations"] != uint64(13) {
			t.Fatalf("golden mismatch %v", r)
		}
		path := filepath.Join(root, engine+".json")
		if err = emit(path, r); err != nil {
			t.Fatal(err)
		}
		reports = append(reports, path)
		if engine != "oracle" {
			if _, err := run(c, "testdata/edge.jsonl"); err == nil {
				t.Fatal("should reject nonempty DB")
			}
		}
	}
	if _, err := compare(reports); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(reports[2])
	if err != nil {
		t.Fatal(err)
	}
	data = bytes.Replace(data, []byte("f41e370a2b10"), []byte("f41e370a2b11"), 1)
	if err = os.WriteFile(reports[2], data, 0600); err != nil {
		t.Fatal(err)
	}
	if _, err = compare(reports); err == nil {
		t.Fatal("bad digest accepted")
	}
}

func TestGeneratedProfiles(t *testing.T) {
	for _, profile := range []string{"mixed", "hot", "read", "write", "scan", "overwrite", "phases", "refresh", "rotating", "shifting"} {
		t.Run(profile, func(t *testing.T) {
			root := t.TempDir()
			g := Generator{Path: filepath.Join(root, "run.jsonl"), Profile: profile, Keys: 73,
				Ops: 47, Batch: 6, ValueBytes: 48, Limit: 4, Seed: 99}
			if err := g.generate(); err != nil {
				t.Fatal(err)
			}
			var ref map[string]any
			for _, engine := range []string{"oracle", "mskv", "pebble"} {
				r, err := run(testConfig(engine, root), g.Path)
				if err != nil {
					t.Fatalf("%s: %v", engine, err)
				}
				if ref == nil {
					ref = r
					continue
				}
				for _, key := range sameFields {
					if r[key] != ref[key] {
						t.Errorf("%s %s mismatch", engine, key)
					}
				}
			}
		})
	}
}

func TestNearestRank(t *testing.T) {
	x := make([]uint64, 1000)
	for i := range x {
		x[i] = uint64(999 - i)
	}
	m := quantiles(x)
	if fmt.Sprint(m["p999"], m["p99"], m["p95"], m["p50"]) != "998 989 949 499" {
		t.Fatal(m)
	}
	hist := m["hist"].([65]uint64)
	if hist[0] != 1 || hist[1] != 1 || hist[2] != 2 || hist[10] != 488 {
		t.Fatal(hist)
	}
}

func TestRejectMalformedTrace(t *testing.T) {
	for _, s := range []string{
		"{}", "{\"op\":\"get\",\"k\":\"01FF\"}", "{\"op\":\"write\",\"items\":[]}",
		"{\"op\":\"get\",\"k\":\"00\"}{}", "{\"op\":\"write\",\"items\":[{\"k\":\"41\",\"v\":\"ff\",\"del\":true}]}",
		"{\"op\":\"prefix\",\"prefix\":\"41\",\"limit\":0}", "{\"op\":\"delete\"}",
	} {
		if _, err := parseOperation([]byte(s)); err == nil {
			t.Errorf("accepted %s", s)
		}
	}
}
