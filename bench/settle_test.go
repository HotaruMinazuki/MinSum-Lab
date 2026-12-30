package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestSettleCopyOnly(t *testing.T) {
	root := t.TempDir()
	g := Generator{Profile: "rotating", Keys: 2048, Ops: 400, ValueBytes: 96, Limit: 8, Batch: 12, Seed: 20261230, Path: filepath.Join(root, "trace.jsonl")}
	if err := g.generate(); err != nil {
		t.Fatal(err)
	}
	c := testConfig("mskv", root)
	c.Policy = "isolate"
	r, err := run(c, g.Path)
	if err != nil {
		t.Fatal(err)
	}
	dest := filepath.Join(root, "copy")
	expected := r["state_sha256"].(string)
	before, err := directoryBytes(c.Path)
	if err != nil {
		t.Fatal(err)
	}
	out, err := settle(c.Path, dest, expected, g.Keys)
	if err != nil {
		t.Fatal(err)
	}
	if out["after"].(map[string]any)["runs"] != 1 {
		t.Fatal("failed to compact")
	}
	after, err := directoryBytes(c.Path)
	if err != nil || before != after {
		t.Fatal("source snapshot changed")
	}
	if _, err = settle(c.Path, dest, expected, g.Keys); err == nil {
		t.Fatal("cannot reuse destination")
	}
	if _, err = os.Stat(c.Path); err != nil {
		t.Fatal(err)
	}
}
