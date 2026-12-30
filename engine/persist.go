package kv

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

const (
	walMagic      = "MSW1"
	manifestMagic = "MSM1"
	frameHeader   = 16
	recordHeader  = 25
	walName       = "WAL.mskv"
	lockName      = "LOCK.mskv"
)

var order = binary.LittleEndian
var crcTable = crc32.MakeTable(crc32.Castagnoli)

func crc(p []byte) uint32 { return crc32.Checksum(p, crcTable) }
func damage(format string, args ...any) error {
	return fmt.Errorf("%w: %s", ErrCorrupt, fmt.Sprintf(format, args...))
}

func encodeRecord(dst []byte, r record) []byte {
	dst = order.AppendUint64(dst, r.seq)
	dst = order.AppendUint64(dst, uint64(r.expires))
	dst = order.AppendUint32(dst, uint32(len(r.key)))
	dst = order.AppendUint32(dst, uint32(len(r.val)))
	if r.dead {
		dst = append(dst, 1)
	} else {
		dst = append(dst, 0)
	}
	dst = append(dst, r.key...)
	return append(dst, r.val...)
}

// Values alias p until explicitly cloned by the caller. Keys own their bytes.
func decodeRecord(p []byte) (record, []byte, error) {
	r, k, tail, err := recordView(p)
	if err == nil {
		r.key = string(k)
	}
	return r, tail, err
}

// Borrow the key only while the data buffer is pinned. Search comparisons
// avoid allocating a string for every binary-search pivot.
func recordView(p []byte) (record, []byte, []byte, error) {
	if len(p) < recordHeader {
		return record{}, nil, nil, damage("short record")
	}
	seq := order.Uint64(p)
	expires := int64(order.Uint64(p[8:]))
	kl := int(order.Uint32(p[16:]))
	vl := int(order.Uint32(p[20:]))
	if seq == 0 || expires < 0 || kl < 0 || vl < 0 || kl > maxKeyBytes || kl > len(p)-recordHeader ||
		vl > len(p)-recordHeader-kl || p[24] > 1 || (p[24] == 1 && (vl != 0 || expires != 0)) {
		return record{}, nil, nil, damage("invalid record")
	}
	k := recordHeader + kl
	return record{"", p[k : k+vl], seq, expires, p[24] == 1}, p[recordHeader:k], p[k+vl:], nil
}

func sealFrame(frame []byte, magic string) {
	copy(frame[:4], magic)
	n := uint32(len(frame) - frameHeader)
	order.PutUint32(frame[4:], n)
	order.PutUint32(frame[8:], ^n)
	order.PutUint32(frame[12:], crc(frame[frameHeader:]))
}
func parseHeader(h []byte, magic string, limit int) (int, error) {
	n := order.Uint32(h[4:])
	if string(h[:4]) != magic || order.Uint32(h[8:]) != ^n || n == 0 || n > uint32(limit) {
		return 0, damage("invalid %s frame header", magic)
	}
	return int(n), nil
}
func writeAll(f *os.File, p []byte) error {
	n, err := f.Write(p)
	if err == nil && n != len(p) {
		return io.ErrShortWrite
	}
	return err
}
func (d *DB) syncFile(f *os.File) error {
	if err := f.Sync(); err != nil {
		return err
	}
	d.c.syncs.Add(1)
	return nil
}

func (d *DB) replay() error {
	info, err := d.wal.Stat()
	if err != nil {
		return err
	}
	end := info.Size()
	var offset int64
	var last uint64
	var h [frameHeader]byte
	for end-offset >= frameHeader {
		if _, err := d.wal.ReadAt(h[:], offset); err != nil {
			return err
		}
		n, err := parseHeader(h[:], walMagic, hardMemBytes)
		if err != nil {
			return fmt.Errorf("WAL at %d: %w", offset, err)
		}
		if int64(n) > end-offset-frameHeader {
			break
		}
		payload := make([]byte, n)
		if _, err = d.wal.ReadAt(payload, offset+frameHeader); err != nil {
			return err
		}
		if crc(payload) != order.Uint32(h[12:]) {
			return damage("WAL checksum at %d", offset)
		}
		var first uint64
		for len(payload) > 0 {
			r, tail, err := decodeRecord(payload)
			if err != nil {
				return err
			}
			if last != 0 && r.seq != last+1 {
				return damage("WAL discontinuity %d after %d", r.seq, last)
			}
			if first == 0 {
				first = r.seq
			}
			last = r.seq
			if r.seq > d.durableSeq {
				if first <= d.durableSeq || r.seq != d.seq+1 {
					return damage("WAL overlaps or skips checkpoint")
				}
				r.val = bytes.Clone(r.val)
				d.apply(r)
				if d.memBytes > d.opts.MemTableBytes {
					return fmt.Errorf("%w: increase MemTableBytes for WAL replay", ErrLimit)
				}
			}
			payload = tail
		}
		if first > d.durableSeq {
			d.c.recoveryBatches.Add(1)
		}
		offset += frameHeader + int64(n)
	}
	d.c.truncated.Store(uint64(end - offset))
	if last <= d.durableSeq {
		offset = 0
	}
	if offset > d.opts.MaxWALBytes {
		return fmt.Errorf("%w: increase MaxWALBytes to replay %d bytes", ErrLimit, offset)
	}
	if offset != end {
		if err = d.wal.Truncate(offset); err != nil {
			return err
		}
		if err = d.syncFile(d.wal); err != nil {
			return err
		}
	}
	_, err = d.wal.Seek(offset, io.SeekStart)
	d.walSize = offset
	d.peakWAL = offset
	return err
}

type descriptor struct {
	RunInfo
	Lo, Hi   []byte
	MaxBlock uint64
}
type manifest struct {
	Generation, DurableSeq, LastID uint64
	Runs                           []descriptor
}

func manifestName(gen uint64) string       { return fmt.Sprintf("mskv-%020d.meta", gen) }
func runName(id uint64, ext string) string { return fmt.Sprintf("mskv-%020d.%s", id, ext) }
func (d *DB) file(name string) string      { return filepath.Join(d.path, name) }

// Only generated names are considered for garbage collection. An uninitialized
// directory with unrelated files is rejected before writing a manifest.
func parseName(name string) (uint64, string, bool) {
	if len(name) < 27 || !strings.HasPrefix(name, "mskv-") || name[25] != '.' {
		return 0, "", false
	}
	for _, b := range name[5:25] {
		if b < '0' || b > '9' {
			return 0, "", false
		}
	}
	id, err := strconv.ParseUint(name[5:25], 10, 64)
	if err != nil || id == 0 {
		return 0, "", false
	}
	ext := name[26:]
	switch ext {
	case "meta", "meta.tmp", "sst", "idx", "sst.tmp", "idx.tmp":
		return id, ext, true
	}
	return 0, "", false
}

func (d *DB) readMetadata(gen uint64) (manifest, error) {
	var m manifest
	f, err := os.Open(d.file(manifestName(gen)))
	if err != nil {
		return m, err
	}
	defer f.Close()
	h := make([]byte, frameHeader)
	if _, err = io.ReadFull(f, h); err != nil {
		return m, damage("manifest header: %v", err)
	}
	n, err := parseHeader(h, manifestMagic, maxMetadataBytes)
	if err != nil {
		return m, err
	}
	stat, err := f.Stat()
	if err != nil {
		return m, err
	}
	if int64(n+frameHeader) != stat.Size() {
		return m, damage("manifest length")
	}
	payload := make([]byte, n)
	if _, err = io.ReadFull(f, payload); err != nil {
		return m, damage("manifest body: %v", err)
	}
	if crc(payload) != order.Uint32(h[12:]) {
		return m, damage("manifest checksum")
	}
	if err = json.Unmarshal(payload, &m); err != nil {
		return m, damage("manifest fields: %v", err)
	}
	if m.Generation != gen || len(m.Runs) > maxRunCount {
		return m, damage("manifest generation or count")
	}
	if len(m.Runs) > d.opts.MaxRuns {
		return m, fmt.Errorf("%w: increase MaxRuns for existing database", ErrLimit)
	}
	var prior uint64
	for _, r := range m.Runs {
		if r.ID <= prior || r.ID > m.LastID || r.MinSeq == 0 || r.MaxSeq < r.MinSeq || r.MaxSeq > m.DurableSeq ||
			r.Blocks == 0 || r.Records < r.Blocks || r.Blocks > r.DataBytes/(recordHeader+4) ||
			r.IndexBytes != r.Blocks*indexEntry || r.MaxBlock > hardMemBytes+4 || r.MaxBlock < recordHeader+4 ||
			len(r.Lo) > maxKeyBytes || len(r.Hi) > maxKeyBytes || bytes.Compare(r.Lo, r.Hi) > 0 {
			return m, damage("invalid descriptor for run %d", r.ID)
		}
		prior = r.ID
	}
	return m, nil
}

func (d *DB) cleanupError(err error) {
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		d.cleanupErr = err
	}
}
func (d *DB) remove(name string) { d.cleanupError(os.Remove(d.file(name))) }

// Publication is the only commit point for a run set change. Any failure after
// attempting it poisons the process-local handle. Both old and new files must
// remain available until recovery decides which generation is committed.
func (d *DB) publish(runs []*run, durable uint64) error {
	if d.generation == ^uint64(0) {
		return ErrLimit
	}
	m := manifest{Generation: d.generation + 1, DurableSeq: durable, LastID: d.lastID}
	for _, r := range runs {
		m.Runs = append(m.Runs, r.descriptor)
	}
	payload, err := json.Marshal(m)
	if err != nil {
		return err
	}
	if len(payload) > maxMetadataBytes {
		return ErrLimit
	}
	frame := append(make([]byte, frameHeader), payload...)
	sealFrame(frame, manifestMagic)
	name := manifestName(m.Generation)
	tmp := d.file(name + ".tmp")
	f, err := os.OpenFile(tmp, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return err
	}
	err = writeAll(f, frame)
	if err == nil {
		d.c.metadataBytes.Add(uint64(len(frame)))
		err = d.syncFile(f)
	}
	if e := f.Close(); err == nil {
		err = e
	}
	if err != nil {
		return err
	}
	d.hook("before-manifest")
	if err = publishFile(tmp, d.file(name)); err != nil {
		return err
	}
	d.hook("after-manifest")
	if err = syncDir(d.path); err != nil {
		return err
	}
	old := d.generation
	d.generation = m.Generation
	d.durableSeq = durable
	d.runs = runs
	if old > 0 {
		d.remove(manifestName(old))
	}
	return nil
}

func (d *DB) load() error {
	files, err := os.ReadDir(d.path)
	if err != nil {
		return err
	}
	var gen uint64
	freshSafe := true
	for _, entry := range files {
		name := entry.Name()
		if name == lockName || name == walName {
			continue
		}
		id, ext, ok := parseName(name)
		if !ok || entry.IsDir() || entry.Type()&os.ModeSymlink != 0 {
			freshSafe = false
			continue
		}
		if ext == "meta" && id > gen {
			gen = id
		}
		if ext != "meta.tmp" || id != 1 {
			freshSafe = false
		}
	}
	if gen == 0 {
		if !freshSafe {
			return fmt.Errorf("%w: refusing to initialize a nonempty or damaged directory", ErrInvalid)
		}
		if fi, e := os.Stat(d.file(walName)); e == nil && fi.Size() != 0 {
			return damage("missing checkpoint")
		}
		d.remove(manifestName(1) + ".tmp")
		d.wal, err = os.OpenFile(d.file(walName), os.O_RDWR|os.O_CREATE, 0600)
		if err != nil {
			return err
		}
		if err = d.syncFile(d.wal); err != nil {
			return err
		}
		return d.publish(nil, 0)
	}
	m, err := d.readMetadata(gen)
	if err != nil {
		return err
	}
	d.generation, d.seq, d.durableSeq, d.lastID = gen, m.DurableSeq, m.DurableSeq, m.LastID
	live := map[uint64]bool{}
	for _, desc := range m.Runs {
		r, err := d.openRun(desc)
		if err != nil {
			return err
		}
		d.runs = append(d.runs, r)
		live[r.ID] = true
	}
	d.wal, err = os.OpenFile(d.file(walName), os.O_RDWR, 0600)
	if err != nil {
		return err
	}
	if err = d.replay(); err != nil {
		return err
	}
	if d.opts.VerifyOnOpen {
		if err = d.verifyRuns(); err != nil {
			return err
		}
	}
	for _, entry := range files {
		id, ext, ok := parseName(entry.Name())
		if !ok || entry.IsDir() || entry.Type()&os.ModeSymlink != 0 {
			continue
		}
		if ext == "meta" && id == gen || (ext == "idx" || ext == "sst") && live[id] {
			continue
		}
		d.remove(entry.Name())
	}
	return nil
}
