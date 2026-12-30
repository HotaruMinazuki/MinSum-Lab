// Package layout counts transfers for a dense dictionary and a paid
// offline rearrangement. The page size is 32*b bytes. The experiment
// counts program requests, without assuming a particular OS page cache.
package layout

import (
	"cmp"
	"container/heap"
	"encoding/binary"
	"errors"
	"io"
	"os"
	"slices"
)

type row struct {
	key, order, value, reserved uint64
}

type account struct {
	Reads  uint64
	Writes uint64
}

func (a account) cost() uint64 { return a.Reads + a.Writes }

type pages struct {
	file     *os.File
	bill     *account
	scratch  []byte
	b, count int
}

func create(dir string, b int, bill *account) (*pages, error) {
	fd, err := os.CreateTemp(dir, "layout-*.bin")
	if err != nil {
		return nil, err
	}
	return &pages{file: fd, bill: bill, scratch: make([]byte, 32*b), b: b}, nil
}

func (p *pages) read(i int, out []row) error {
	if len(out) != p.b || i < 0 || i >= p.count {
		return errors.New("invalid page read")
	}
	raw := p.scratch
	n, err := p.file.ReadAt(raw, int64(i)*int64(len(raw)))
	if err != nil {
		return err
	}
	if n != len(raw) {
		return io.ErrUnexpectedEOF
	}
	p.bill.Reads++
	le := binary.LittleEndian
	for j := range out {
		z := raw[32*j:]
		out[j] = row{le.Uint64(z), le.Uint64(z[8:]), le.Uint64(z[16:]), le.Uint64(z[24:])}
	}
	return nil
}

func (p *pages) appendPage(in []row) error {
	if len(in) != p.b {
		return errors.New("incomplete page")
	}
	le := binary.LittleEndian
	for j, r := range in {
		z := p.scratch[32*j:]
		le.PutUint64(z, r.key)
		le.PutUint64(z[8:], r.order)
		le.PutUint64(z[16:], r.value)
		le.PutUint64(z[24:], r.reserved)
	}
	n, err := p.file.WriteAt(p.scratch, int64(p.count)*int64(len(p.scratch)))
	if err != nil {
		return err
	}
	if n != len(p.scratch) {
		return io.ErrShortWrite
	}
	p.bill.Writes++
	p.count++
	return nil
}

// The producer is only called in increasing order. During input construction
// it supplies dense keys/values. During advice construction it supplies keys
// and positions only. No other stage can access the workload generator.
func writeStream(dst *pages, n int, next func(int) row) error {
	if n%dst.b != 0 {
		return errors.New("unaligned stream")
	}
	buf := make([]row, dst.b)
	for i := 0; i < n; i += dst.b {
		for j := range buf {
			buf[j] = next(i + j)
		}
		if err := dst.appendPage(buf); err != nil {
			return err
		}
	}
	return nil
}

func byKey(x, y row) int   { return cmp.Compare(x.key, y.key) }
func byOrder(x, y row) int { return cmp.Compare(x.order, y.order) }

// Sort runs of b pages in RAM. The fan-in for the next pass is
// 64*c, no more than 4*b under the experiment's parameter choice.
func runs(src, dst *pages, by func(row, row) int) error {
	b := src.b
	if dst.b != b || src.count%b != 0 {
		return errors.New("invalid run geometry")
	}
	chunk := make([]row, b*b)
	for i := 0; i < src.count; i += b {
		for j := 0; j < b; j++ {
			if err := src.read(i+j, chunk[j*b:(j+1)*b]); err != nil {
				return err
			}
		}
		slices.SortFunc(chunk, by)
		for j := 0; j < b; j++ {
			if err := dst.appendPage(chunk[j*b : (j+1)*b]); err != nil {
				return err
			}
		}
	}
	return nil
}

type cursor struct {
	buf             []row
	slot, next, end int
}

func (c *cursor) head() row { return c.buf[c.slot] }

type queue struct {
	cursors []*cursor
	by      func(row, row) int
}

func (q queue) Len() int           { return len(q.cursors) }
func (q queue) Less(i, j int) bool { return q.by(q.cursors[i].head(), q.cursors[j].head()) < 0 }
func (q queue) Swap(i, j int)      { q.cursors[i], q.cursors[j] = q.cursors[j], q.cursors[i] }
func (q *queue) Push(x any)        { q.cursors = append(q.cursors, x.(*cursor)) }
func (q *queue) Pop() any {
	a := q.cursors
	n := len(a) - 1
	c := a[n]
	a[n] = nil
	q.cursors = a[:n]
	return c
}

func merge(src *pages, by func(row, row) int, emit func(row) error) error {
	b := src.b
	if src.count%b != 0 || src.count/b > 4*b {
		return errors.New("excessive fan-in")
	}
	q := queue{by: by}
	for i := 0; i < src.count; i += b {
		c := &cursor{buf: make([]row, b), next: i + 1, end: i + b}
		if err := src.read(i, c.buf); err != nil {
			return err
		}
		q.cursors = append(q.cursors, c)
	}
	heap.Init(&q)
	for q.Len() > 0 {
		c := q.cursors[0]
		if err := emit(c.head()); err != nil {
			return err
		}
		c.slot++
		if c.slot == b {
			if c.next == c.end {
				heap.Pop(&q)
				continue
			}
			if err := src.read(c.next, c.buf); err != nil {
				return err
			}
			c.next++
			c.slot = 0
		}
		heap.Fix(&q, 0)
	}
	return nil
}

// Merge the keys against a sequential scan of the paid base. Even the
// unread suffix of the base is charged. No advice value is accepted.
func join(base, sorted, dst *pages) error {
	b := base.b
	data, out := make([]row, b), make([]row, b)
	i, n := -1, 0
	var last uint64
	err := merge(sorted, byKey, func(x row) error {
		if x.key >= uint64(base.count*b) || x.value != 0 || x.reserved != 0 ||
			(n != 0 && x.key <= last) {
			return errors.New("malformed advice")
		}
		last = x.key
		for i < int(x.key)/b {
			i++
			if err := base.read(i, data); err != nil {
				return err
			}
		}
		at := data[int(x.key)%b]
		if at.key != x.key {
			return errors.New("base is not dense")
		}
		x.value = at.value
		out[n%b] = x
		n++
		if n%b == 0 {
			return dst.appendPage(out)
		}
		return nil
	})
	if err != nil {
		return err
	}
	if n%b != 0 {
		return errors.New("partial join")
	}
	for i++; i < base.count; i++ {
		if err = base.read(i, data); err != nil {
			return err
		}
	}
	return nil
}

// Pack one page per group of b future queries. The rows inside each
// page are in key order. The full base remains available for fallback.
func pack(sorted, dst *pages) error {
	buf := make([]row, dst.b)
	n := 0
	return merge(sorted, byOrder, func(x row) error {
		if x.order != uint64(n) {
			return errors.New("invalid ordinal")
		}
		buf[n%len(buf)] = x
		n++
		if n%len(buf) == 0 {
			slices.SortFunc(buf, byKey)
			return dst.appendPage(buf)
		}
		return nil
	})
}

type direct struct {
	base  *pages
	tags  []int
	cache []row
}

func newDirect(base *pages, slots int) *direct {
	return &direct{base, make([]int, slots), make([]row, slots*base.b)}
}

func (d *direct) get(k uint64) (uint64, bool, error) {
	b := d.base.b
	if k >= uint64(b*d.base.count) {
		return 0, false, nil
	}
	p := int(k) / b
	i := p % len(d.tags)
	buf := d.cache[b*i : b*(i+1)]
	if d.tags[i] != p+1 {
		if err := d.base.read(p, buf); err != nil {
			return 0, false, err
		}
		d.tags[i] = p + 1
	}
	rec := buf[int(k)%b]
	if rec.key != k {
		return 0, false, errors.New("wrong base row")
	}
	return rec.value, true, nil
}

type reader struct {
	tape     *pages
	fallback *direct
	page     []row
	next     int
}

func (r *reader) get(key uint64) (uint64, bool, error) {
	i := r.next
	r.next++
	if i < r.tape.count*r.tape.b {
		if i%r.tape.b == 0 {
			if err := r.tape.read(i/r.tape.b, r.page); err != nil {
				return 0, false, err
			}
		}
		j, ok := slices.BinarySearchFunc(r.page, row{key: key}, byKey)
		if ok {
			return r.page[j].value, true, nil
		}
	}
	return r.fallback.get(key)
}
