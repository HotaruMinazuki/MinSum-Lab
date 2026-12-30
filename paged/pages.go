// Package paged implements a synchronous reference data path for the
// cold-file model. New stores are scratch stores. See README.md for scope.
package paged

import (
	"cmp"
	"container/heap"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"os"
	"path/filepath"
	"slices"
	"sync"
)

const (
	PageBytes  = 4096
	Slots      = 64
	slotBytes  = PageBytes / Slots
	ValueBytes = 48
)

type Record struct {
	Key    uint64
	Value  [ValueBytes]byte
	Delete bool
}

type Stats struct {
	Queries, Batches, Fresh, Replaced                    uint64
	Writes, Scans, Probes, Extra, Cleanings, Born, Wakes uint64
	Live, Files, Pages, PeakPages, PeakBuffers, Jobs     uint64
}

func (s Stats) Cost() uint64 { return s.Writes + s.Scans + s.Probes }

type run struct {
	path string
	rows int
	last []uint64
}

type Store struct {
	mu      sync.Mutex
	dir     string
	serial  uint64
	compact bool
	plan    planner
	index   map[uint64]*run
	files   []*run
	stats   Stats
	poison  error
	owned   map[string]struct{}
}

// New creates a new subdirectory of an existing parent. It never
// opens or modifies an existing database. Compact enables sparse-run cleanup.
func New(parent string, compact bool) (*Store, error) {
	if parent == "" {
		parent = os.TempDir()
	}
	abs, err := filepath.Abs(parent)
	if err != nil {
		return nil, err
	}
	dir, err := os.MkdirTemp(abs, "paged-")
	if err != nil {
		return nil, err
	}
	// One query advances by exactly one page of service in either mode.
	ticks := int64(Slots)
	return &Store{dir: dir, compact: compact, plan: planner{ticks: ticks}, index: make(map[uint64]*run), owned: make(map[string]struct{})}, nil
}

func (s *Store) Stats() Stats {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.stats
}

var le = binary.LittleEndian

func encode(dst []byte, r Record) {
	clear(dst)
	le.PutUint64(dst, r.Key)
	if r.Delete {
		dst[8] = 1
	} else {
		copy(dst[12:60], r.Value[:])
	}
	le.PutUint32(dst[60:], crc32.ChecksumIEEE(dst[:60]))
}

func decode(src []byte) (Record, error) {
	if crc32.ChecksumIEEE(src[:60]) != le.Uint32(src[60:]) || src[8] > 1 {
		return Record{}, errors.New("corrupt data slot")
	}
	r := Record{Key: le.Uint64(src), Delete: src[8] == 1}
	copy(r.Value[:], src[12:60])
	return r, nil
}

func pages(n int) int { return (n + Slots - 1) / Slots }

// A read requests exactly one logical page. Only one input descriptor
// needs to be open even at high fan-in. The OS may cache or prefetch it.
func (r *run) page(i int, buf []byte) error {
	f, err := os.Open(r.path)
	if err != nil {
		return err
	}
	n, err := f.ReadAt(buf, int64(i)*PageBytes)
	closed := f.Close()
	if err != nil {
		return err
	}
	if n != PageBytes {
		return io.ErrUnexpectedEOF
	}
	return closed
}

func (s *Store) lookup(key uint64) (Record, bool, error) {
	var answer Record
	var buf [PageBytes]byte
	found := false
	for _, file := range s.files {
		i, _ := slices.BinarySearch(file.last, key)
		if i == len(file.last) {
			i--
		}
		if err := file.page(i, buf[:]); err != nil {
			return Record{}, false, err
		}
		s.stats.Probes++
		for j := 0; j < min(Slots, file.rows-i*Slots); j++ {
			rec, err := decode(buf[j*slotBytes : (j+1)*slotBytes])
			if err != nil {
				return Record{}, false, err
			}
			if rec.Key == key && s.index[key] == file {
				answer = rec
				found = true
			}
		}
	}
	if !found && s.index[key] != nil {
		return Record{}, false, errors.New("missing current record")
	}
	if !found || answer.Delete {
		return Record{}, false, nil
	}
	return answer, true, nil
}

type stream struct {
	file     *run
	data     *[PageBytes]byte
	inserted []Record
	cursor   int
	row      Record
}

func (st *stream) next(s *Store, batch map[uint64]Record) (bool, error) {
	if st.file == nil {
		if st.cursor == len(st.inserted) {
			return false, nil
		}
		st.row = st.inserted[st.cursor]
		st.cursor++
		return true, nil
	}
	for st.cursor < st.file.rows {
		col := st.cursor % Slots
		if col == 0 {
			if err := st.file.page(st.cursor/Slots, st.data[:]); err != nil {
				return false, err
			}
			s.stats.Scans++
		}
		rec, err := decode(st.data[col*slotBytes : (col+1)*slotBytes])
		if err != nil {
			return false, err
		}
		st.cursor++
		if _, fresh := batch[rec.Key]; !fresh && s.index[rec.Key] == st.file {
			st.row = rec
			return true, nil
		}
	}
	return false, nil
}

type mergeHeap []*stream

func (q mergeHeap) Len() int           { return len(q) }
func (q mergeHeap) Less(i, j int) bool { return q[i].row.Key < q[j].row.Key }
func (q mergeHeap) Swap(i, j int)      { q[i], q[j] = q[j], q[i] }
func (q *mergeHeap) Push(x any)        { *q = append(*q, x.(*stream)) }
func (q *mergeHeap) Pop() any {
	a := *q
	v := a[len(a)-1]
	a[len(a)-1] = nil
	*q = a[:len(a)-1]
	return v
}

func (s *Store) writeRun(sources []*run, input []Record, batch map[uint64]Record, group *file, dest map[uint64]*run) (*run, error) {
	want := len(group.rows)
	s.serial++
	r := &run{path: filepath.Join(s.dir, fmt.Sprintf("%016x.run", s.serial)), rows: want}
	for _, x := range group.rows {
		if dest[x.key] != nil {
			return nil, errors.New("duplicate target")
		}
		dest[x.key] = r
	}
	fd, err := os.OpenFile(r.path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return nil, err
	}
	s.owned[r.path] = struct{}{}
	defer func() {
		if fd != nil {
			fd.Close()
		}
	}()
	s.stats.PeakBuffers = max(s.stats.PeakBuffers, uint64(1+len(sources)))
	var q mergeHeap
	add := func(st *stream) error {
		ok, e := st.next(s, batch)
		if e == nil && ok {
			heap.Push(&q, st)
		}
		return e
	}
	if len(input) != 0 {
		slices.SortFunc(input, func(a, b Record) int { return cmp.Compare(a.Key, b.Key) })
		if err = add(&stream{inserted: input}); err != nil {
			return nil, err
		}
	}
	for _, old := range sources {
		if err = add(&stream{file: old, data: new([PageBytes]byte)}); err != nil {
			return nil, err
		}
	}
	var out [PageBytes]byte
	count := 0
	var last uint64
	for len(q) > 0 {
		st := heap.Pop(&q).(*stream)
		v := st.row
		if (count > 0 && v.Key <= last) || dest[v.Key] != r {
			return nil, errors.New("source or ordering mismatch")
		}
		last = v.Key
		slot := count % Slots
		encode(out[slot*slotBytes:(slot+1)*slotBytes], v)
		count++
		if count%Slots == 0 || count == want {
			n, e := fd.Write(out[:])
			if e != nil {
				return nil, e
			}
			if n != PageBytes {
				return nil, io.ErrShortWrite
			}
			s.stats.Writes++
			r.last = append(r.last, last)
			clear(out[:])
		}
		if err = add(st); err != nil {
			return nil, err
		}
	}
	if count != want || len(r.last) != pages(want) {
		return nil, errors.New("incomplete output")
	}
	err = fd.Close()
	fd = nil
	return r, err
}
