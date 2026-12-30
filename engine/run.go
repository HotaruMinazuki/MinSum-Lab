package kv

import (
	"bufio"
	"bytes"
	"container/list"
	"errors"
	"fmt"
	"io"
	"os"
	"sync"
)

const (
	indexEntry  = 64
	indexPage   = 4096
	indexPrefix = 36
)

type run struct {
	descriptor
	data, index *os.File
	view        readViews
}

func (r *run) close() error { return errors.Join(r.view.close(), r.data.Close(), r.index.Close()) }

func (d *DB) openRun(meta descriptor) (*run, error) {
	data, err := os.Open(d.file(runName(meta.ID, "sst")))
	if err != nil {
		return nil, err
	}
	index, err := os.Open(d.file(runName(meta.ID, "idx")))
	if err != nil {
		data.Close()
		return nil, err
	}
	r := &run{descriptor: meta, data: data, index: index}
	for file, n := range map[*os.File]uint64{data: r.DataBytes, index: r.IndexBytes} {
		st, e := file.Stat()
		if e != nil {
			r.close()
			return nil, e
		}
		if uint64(st.Size()) != n {
			r.close()
			return nil, damage("length of %s", file.Name())
		}
	}
	if d.opts.ReadOnlyMaps {
		if err := r.mapReadOnly(); err != nil {
			r.close()
			return nil, err
		}
	}
	return r, nil
}

type cacheKey struct {
	id, off uint64
	index   bool
}
type cached struct {
	key cacheKey
	buf []byte
}
type cache struct {
	mu                   sync.Mutex
	lru                  list.List
	items                map[cacheKey]*list.Element
	used, limit, pending int
}

func (c *cache) get(key cacheKey) []byte {
	if c.limit <= 0 {
		return nil
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	e := c.items[key]
	if e == nil {
		return nil
	}
	c.lru.MoveToFront(e)
	return e.Value.(cached).buf
}
func (c *cache) put(key cacheKey, p []byte) {
	charge := len(p) + 128
	if charge > c.limit {
		return
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	if _, ok := c.items[key]; ok || charge > c.limit-c.pending {
		return
	}
	c.makeRoom(charge)
	c.items[key] = c.lru.PushFront(cached{key, p})
	c.used += charge
}
func (c *cache) makeRoom(charge int) {
	for c.used+charge > c.limit {
		tail := c.lru.Back()
		item := tail.Value.(cached)
		delete(c.items, item.key)
		c.used -= len(item.buf) + 128
		c.lru.Remove(tail)
	}
}
func (c *cache) size() int { c.mu.Lock(); defer c.mu.Unlock(); return c.used }

type ioKind uint8

const (
	pointIO ioKind = iota
	scanIO
	mergeIO
	verifyIO
)

type sourceIO struct {
	d    *DB
	kind ioKind
	pace *pacer
}

func (src sourceIO) read(r *run, index bool, off uint64, n int) ([]byte, error) {
	key := cacheKey{r.ID, off, index}
	f := r.data
	size := r.DataBytes
	if index {
		f = r.index
		size = r.IndexBytes
	}
	if n < 1 || uint64(n) > size || off > size-uint64(n) {
		return nil, damage("run %d read outside extent", r.ID)
	}
	c := &src.d.c
	if !index {
		if src.kind == pointIO {
			c.pointBlocks.Add(1)
		}
		if src.kind == scanIO {
			c.scanBlocks.Add(1)
		}
	}
	cacheable := src.kind == pointIO || src.kind == scanIO
	if cacheable && r.view.data != nil {
		p := r.view.data
		if index {
			p = r.view.index
		}
		c.mappedBytes.Add(uint64(n))
		return p[off : off+uint64(n) : off+uint64(n)], nil
	}
	if cacheable && src.d.cache.limit > 0 {
		if p := src.d.cache.get(key); p != nil {
			if len(p) != n {
				return nil, damage("cached extent length mismatch")
			}
			c.cacheHits.Add(1)
			return p, nil
		}
		c.cacheMisses.Add(1)
	}
	if src.pace != nil {
		if err := src.pace.wait(n); err != nil {
			return nil, err
		}
	}
	p := make([]byte, n)
	count, err := f.ReadAt(p, int64(off))
	switch src.kind {
	case mergeIO:
		c.mergeReadBytes.Add(uint64(count))
	case verifyIO:
		c.verifyReadBytes.Add(uint64(count))
	default:
		c.readBytes.Add(uint64(count))
	}
	if err != nil {
		return nil, fmt.Errorf("run %d at %d: %w", r.ID, off, err)
	}
	if count != n {
		return nil, io.ErrUnexpectedEOF
	}
	if cacheable {
		src.d.cache.put(key, p)
	}
	return p, nil
}

// Fixed-width index entries allow binary search without retaining one key
// per data block in RAM. Long, equal prefixes use the key in the data block.
type blockRef struct {
	off               uint64
	n, keyOff, keyLen int
	keyCRC            uint32
	prefix            []byte
}
type indexCursor struct {
	src     sourceIO
	r       *run
	page    []byte
	pageOff uint64
}

func (ic *indexCursor) at(i uint64) (blockRef, error) {
	r := ic.r
	if i >= r.Blocks {
		return blockRef{}, damage("run %d block number", r.ID)
	}
	off := i * indexEntry
	pageOff := off / indexPage * indexPage
	if ic.page == nil || pageOff != ic.pageOff {
		p, err := ic.src.read(r, true, pageOff, int(min(uint64(indexPage), r.IndexBytes-pageOff)))
		if err != nil {
			return blockRef{}, err
		}
		ic.page = p
		ic.pageOff = pageOff
	}
	p := ic.page[off-pageOff : off-pageOff+indexEntry]
	if crc(p[:60]) != order.Uint32(p[60:]) {
		return blockRef{}, damage("run %d index checksum %d", r.ID, i)
	}
	q := blockRef{off: order.Uint64(p), n: int(order.Uint32(p[8:])),
		keyOff: int(order.Uint32(p[12:])), keyLen: int(order.Uint32(p[16:])),
		keyCRC: order.Uint32(p[20:]), prefix: p[24:60]}
	if q.n < recordHeader+12 || uint64(q.n) > r.MaxBlock || q.keyOff < recordHeader ||
		q.keyLen < 0 || q.keyLen > maxKeyBytes || q.keyOff > q.n-12-q.keyLen ||
		uint64(q.n) > r.DataBytes || q.off > r.DataBytes-uint64(q.n) {
		return blockRef{}, damage("run %d index fields %d", r.ID, i)
	}
	q.prefix = q.prefix[:min(q.keyLen, indexPrefix)]
	return q, nil
}

type dataBlock struct {
	payload, offsets []byte
	count            int
}

func (b dataBlock) encoded(i int) ([]byte, error) {
	if i < 0 || i >= b.count {
		return nil, damage("record index")
	}
	start := int(order.Uint32(b.offsets[i*4:]))
	end := len(b.payload)
	if i+1 < b.count {
		end = int(order.Uint32(b.offsets[(i+1)*4:]))
	}
	if start < 0 || start >= end || end > len(b.payload) {
		return nil, damage("record offsets")
	}
	return b.payload[start:end], nil
}
func (b dataBlock) at(i int) (record, error) {
	row, e := b.encoded(i)
	if e != nil {
		return record{}, e
	}
	r, tail, err := decodeRecord(row)
	if err != nil {
		return record{}, err
	}
	if len(tail) != 0 {
		return record{}, damage("record size")
	}
	return r, nil
}
func (ic *indexCursor) load(ref blockRef) (dataBlock, error) {
	p, err := ic.src.read(ic.r, false, ref.off, ref.n)
	if err != nil {
		return dataBlock{}, err
	}
	if crc(p[:len(p)-4]) != order.Uint32(p[len(p)-4:]) {
		return dataBlock{}, damage("run %d block checksum at %d", ic.r.ID, ref.off)
	}
	n := int(order.Uint32(p[len(p)-8:]))
	if n < 1 || n > (len(p)-8)/(recordHeader+4) {
		return dataBlock{}, damage("block record count")
	}
	stop := len(p) - 8
	first := stop - 4*n
	b := dataBlock{p[:first], p[first:stop], n}
	if order.Uint32(b.offsets) != 0 || int(order.Uint32(b.offsets[(n-1)*4:])) != ref.keyOff-recordHeader ||
		ref.keyOff > first-ref.keyLen {
		return dataBlock{}, damage("run %d index inconsistent with data", ic.r.ID)
	}
	last := p[ref.keyOff : ref.keyOff+ref.keyLen]
	if crc(last) != ref.keyCRC || !bytes.HasPrefix(last, ref.prefix) {
		return dataBlock{}, damage("run %d separator", ic.r.ID)
	}
	return b, nil
}
func (ic *indexCursor) lowerBound(key []byte) (uint64, error) {
	lo, hi := uint64(0), ic.r.Blocks
	for lo < hi {
		mid := lo + (hi-lo)/2
		ref, err := ic.at(mid)
		if err != nil {
			return 0, err
		}
		cmp := bytes.Compare(ref.prefix, key)
		if ref.keyLen > indexPrefix && len(key) > indexPrefix && bytes.Equal(ref.prefix, key[:indexPrefix]) {
			b, err := ic.load(ref)
			if err != nil {
				return 0, err
			}
			cmp = bytes.Compare(b.payload[ref.keyOff:ref.keyOff+ref.keyLen], key)
		}
		if cmp < 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo, nil
}
func (b dataBlock) lowerBound(key []byte) (int, error) {
	lo, hi := 0, b.count
	for lo < hi {
		mid := lo + (hi-lo)/2
		row, err := b.encoded(mid)
		if err != nil {
			return 0, err
		}
		_, k, tail, err := recordView(row)
		if err != nil {
			return 0, err
		}
		if len(tail) != 0 {
			return 0, damage("record size")
		}
		if bytes.Compare(k, key) < 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo, nil
}

type builder struct {
	directory             []byte
	filter                []byte
	d                     *DB
	meta                  descriptor
	data, index           *os.File
	ib                    *bufio.Writer
	buf                   []byte
	offsets               []uint32
	pace                  *pacer // non-nil only for a compaction
	finalData, finalIndex bool
}

func (d *DB) newBuilder(id, tick uint64, pace *pacer) (*builder, error) {
	b := &builder{d: d, pace: pace}
	b.meta.ID = id
	b.meta.CreatedTick = tick
	data, err := os.OpenFile(d.file(runName(id, "sst.tmp")), os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return nil, err
	}
	idx, err := os.OpenFile(d.file(runName(id, "idx.tmp")), os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		data.Close()
		os.Remove(data.Name())
		return nil, err
	}
	b.data, b.index = data, idx
	b.ib = bufio.NewWriterSize(idx, 64<<10)
	return b, nil
}
func (b *builder) discard() {
	b.finishDirectory(false)
	if b.data != nil {
		b.data.Close()
		b.data = nil
	}
	if b.index != nil {
		b.index.Close()
		b.index = nil
	}
	for _, ext := range []string{"sst.tmp", "idx.tmp"} {
		os.Remove(b.d.file(runName(b.meta.ID, ext)))
	}
	if b.finalData {
		os.Remove(b.d.file(runName(b.meta.ID, "sst")))
	}
	if b.finalIndex {
		os.Remove(b.d.file(runName(b.meta.ID, "idx")))
	}
}
func (b *builder) add(r record) error {
	if b.meta.Records != 0 && string(b.meta.Hi) >= r.key {
		return damage("unordered output")
	}
	n := recordHeader + len(r.key) + len(r.val)
	if len(b.offsets) > 0 && len(b.buf)+4*len(b.offsets)+n+12 > b.d.opts.BlockBytes {
		if err := b.flushBlock(); err != nil {
			return err
		}
	}
	b.offsets = append(b.offsets, uint32(len(b.buf)))
	b.mark(r.key)
	start := len(b.buf)
	b.buf = encodeRecord(b.buf, r)
	if b.directory != nil {
		b.indexRecord(r.key, b.meta.DataBytes+uint64(start), b.buf[start:])
	}
	if b.meta.Records == 0 {
		b.meta.Lo = []byte(r.key)
		b.meta.MinSeq = r.seq
	}
	b.meta.Hi = append(b.meta.Hi[:0], r.key...)
	b.meta.MinSeq = min(b.meta.MinSeq, r.seq)
	b.meta.MaxSeq = max(b.meta.MaxSeq, r.seq)
	b.meta.Records++
	return nil
}
func (b *builder) flushBlock() error {
	if len(b.offsets) == 0 {
		return nil
	}
	p := b.buf
	for _, off := range b.offsets {
		p = order.AppendUint32(p, off)
	}
	p = order.AppendUint32(p, uint32(len(b.offsets)))
	p = order.AppendUint32(p, crc(p))
	var idx [indexEntry]byte
	order.PutUint64(idx[:], b.meta.DataBytes)
	order.PutUint32(idx[8:], uint32(len(p)))
	order.PutUint32(idx[12:], b.offsets[len(b.offsets)-1]+recordHeader)
	order.PutUint32(idx[16:], uint32(len(b.meta.Hi)))
	order.PutUint32(idx[20:], crc(b.meta.Hi))
	copy(idx[24:60], b.meta.Hi)
	order.PutUint32(idx[60:], crc(idx[:60]))
	size := len(p) + indexEntry
	if b.pace != nil {
		projected := b.meta.Bytes() + uint64(size)
		if projected > uint64(b.d.opts.MaxTempBytes) {
			return fmt.Errorf("%w: compaction output > MaxTempBytes", ErrLimit)
		}
		if err := b.pace.wait(size); err != nil {
			return err
		}
		b.d.c.recordTemp(int64(projected))
	}
	if err := writeAll(b.data, p); err != nil {
		return err
	}
	if _, err := b.ib.Write(idx[:]); err != nil {
		return err
	}
	if b.pace == nil {
		b.d.c.flushBytes.Add(uint64(size))
	} else {
		b.d.c.mergeBytes.Add(uint64(size))
	}
	b.meta.DataBytes += uint64(len(p))
	b.meta.IndexBytes += indexEntry
	b.meta.MaxBlock = max(b.meta.MaxBlock, uint64(len(p)))
	b.meta.Blocks++
	b.buf = p[:0]
	b.offsets = b.offsets[:0]
	return nil
}

// A completed file pair is still invisible until its manifest is published.
func (b *builder) finish() (*run, error) {
	if b.meta.Records == 0 {
		b.discard()
		return nil, nil
	}
	if err := b.flushBlock(); err != nil {
		return nil, err
	}
	if err := b.ib.Flush(); err != nil {
		return nil, err
	}
	for _, f := range []*os.File{b.data, b.index} {
		if err := b.d.syncFile(f); err != nil {
			return nil, err
		}
		if err := f.Close(); err != nil {
			return nil, err
		}
	}
	b.data, b.index = nil, nil
	publish := func(ext string) error {
		name := b.d.file(runName(b.meta.ID, ext))
		return publishFile(name+".tmp", name)
	}
	if err := publish("sst"); err != nil {
		return nil, err
	}
	b.finalData = true
	if err := publish("idx"); err != nil {
		return nil, err
	}
	b.finalIndex = true
	if err := syncDir(b.d.path); err != nil {
		return nil, err
	}
	b.d.hook("after-run-sync")
	out, err := b.d.openRun(b.meta)
	if err == nil && len(b.filter) > 0 {
		b.d.cache.put(filterKey(b.meta.ID), b.filter)
		b.filter = nil
	}
	b.finishDirectory(err == nil)
	return out, err
}
