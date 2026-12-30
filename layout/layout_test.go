package layout

import (
	"bytes"
	"encoding/json"
	"math/rand"
	"os"
	"testing"
)

type trace struct {
	Slots, PageBytes, Augmentation, Put, Get                       int
	OfflinePages, DirectPages                                      int
	Ingest, Advice, SortKeys, Join, SortOrder, Pack, Serve, Lookup account
	Offline, Direct, MeanLower                                     uint64
}

func files(t *testing.T, b int, bill *account) *pages {
	t.Helper()
	p, err := create(t.TempDir(), b, bill)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		info, err := p.file.Stat()
		if err != nil || info.Size() != int64(p.count)*int64(32*p.b) {
			t.Error("incorrect stream size")
		}
		if e := p.file.Close(); e != nil {
			t.Error(e)
		}
	})
	return p
}

// The generator and checker have separate value and request streams.
// Neither server receives the generator state or the answer array.
func simulate(t *testing.T, b, c int) trace {
	t.Helper()
	if c < 1 || b < 16*c {
		t.Fatal("parameters violate fan-in or state bound")
	}
	n := 128 * c * b * b
	steps := n / 2
	a := trace{Slots: b, PageBytes: 32 * b, Augmentation: c, Put: n, Get: steps,
		OfflinePages: 8 * b, DirectPages: 8 * b * c, MeanLower: uint64(steps / 4)}
	data := make([]uint64, n)
	values := rand.New(rand.NewSource(80112))
	for i := range data {
		data[i] = values.Uint64()
	}
	base := files(t, b, &a.Ingest)
	must := func(e error) {
		if e != nil {
			t.Fatal(e)
		}
	}
	must(writeStream(base, n, func(i int) row { return row{key: uint64(i), value: data[i]} }))
	perm := rand.New(rand.NewSource(772403)).Perm(n)[:steps]
	// Run the direct-address baseline first. The only public argument
	// to each lookup is the next key.
	base.bill = &a.Lookup
	client := newDirect(base, 7*b*c)
	for _, k := range perm {
		v, ok, e := client.get(uint64(k))
		if e != nil || !ok || v != data[k] {
			t.Fatal("direct mismatch")
		}
	}
	a.Direct = a.Ingest.cost() + a.Lookup.cost()

	advice := files(t, b, &a.Advice)
	must(writeStream(advice, steps, func(i int) row { return row{key: uint64(perm[i]), order: uint64(i)} }))
	advice.bill = &a.SortKeys
	sorted := files(t, b, &a.SortKeys)
	must(runs(advice, sorted, byKey))
	sorted.bill = &a.Join
	base.bill = &a.Join
	joined := files(t, b, &a.Join)
	must(join(base, sorted, joined))
	joined.bill = &a.SortOrder
	positioned := files(t, b, &a.SortOrder)
	must(runs(joined, positioned, byOrder))
	positioned.bill = &a.Pack
	tape := files(t, b, &a.Pack)
	must(pack(positioned, tape))
	base.bill = &a.Serve
	tape.bill = &a.Serve
	offline := reader{tape: tape, fallback: newDirect(base, 1), page: make([]row, b)}
	for _, k := range perm {
		v, ok, e := offline.get(uint64(k))
		if e != nil || !ok || v != data[k] {
			t.Fatal("packed mismatch")
		}
	}
	p := uint64(steps / b)
	if a.Ingest != (account{0, 2 * p}) || a.Advice != (account{0, p}) || a.SortKeys != (account{p, p}) ||
		a.Join != (account{3 * p, p}) || a.SortOrder != (account{p, p}) || a.Pack != (account{p, p}) || a.Serve != (account{p, 0}) {
		t.Fatalf("phase counts %+v", a)
	}
	a.Offline = a.Ingest.cost() + a.Advice.cost() + a.SortKeys.cost() + a.Join.cost() +
		a.SortOrder.cost() + a.Pack.cost() + a.Serve.cost()
	if a.Offline != 7*uint64(n/b) || a.Offline*uint64(b) != 56*a.MeanLower {
		t.Fatal("bill")
	}
	// Check fallback outside the measured trace, including a different
	// request at the start and an absent key.
	var audit account
	tape.bill, base.bill = &audit, &audit
	offline.next = 0
	v, ok, e := offline.get(uint64(perm[b]))
	if e != nil || !ok || v != data[perm[b]] || audit.Reads != 2 {
		t.Fatal("cannot fall back to dense file")
	}
	if _, ok, e = offline.get(uint64(n + 1)); ok || e != nil {
		t.Fatal("absent key")
	}
	return a
}

func TestLayout(t *testing.T) {
	var all []trace
	for _, size := range [][2]int{{16, 1}, {32, 1}, {64, 1}, {64, 2}, {128, 1}} {
		all = append(all, simulate(t, size[0], size[1]))
	}
	raw, err := json.MarshalIndent(all, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	raw = append(raw, '\n')
	const file = "trials.json"
	if os.Getenv("LAYOUT_REGENERATE") == "1" {
		if e := os.WriteFile(file, raw, 0644); e != nil {
			t.Fatal(e)
		}
	}
	saved, e := os.ReadFile(file)
	if e != nil || !bytes.Equal(bytes.ReplaceAll(saved, []byte("\r\n"), []byte("\n")), raw) {
		t.Fatalf("trace drift %v\n%s", e, raw)
	}
}

func TestBadAdvice(t *testing.T) {
	const b = 16
	var bill account
	base := files(t, b, &bill)
	advice := files(t, b, &bill)
	dst := files(t, b, &bill)
	must := func(e error) {
		if e != nil {
			t.Fatal(e)
		}
	}
	must(writeStream(base, b*b, func(i int) row { return row{key: uint64(i), value: uint64(i + 2)} }))
	must(writeStream(advice, b*b, func(i int) row { return row{key: uint64(i), value: 7} }))
	if e := join(base, advice, dst); e == nil {
		t.Fatal("advice carried an answer")
	}
	bad := files(t, b, &bill)
	must(writeStream(bad, b*b, func(i int) row { return row{key: uint64(i / 2)} }))
	if e := join(base, bad, dst); e == nil {
		t.Fatal("repeated key in permutation")
	}
	if e := pack(bad, dst); e == nil {
		t.Fatal("incorrect positions")
	}
}
