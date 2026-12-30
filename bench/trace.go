package main

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"os"
	"strings"

	kv "minsumkv"
)

const traceLineLimit = 16 << 20

type rawItem struct {
	K   *string
	V   *string
	Del bool
}
type rawOperation struct {
	Op                    string
	K, Start, End, Prefix *string
	Items                 []rawItem
	Limit                 int
}

func decodeHex(s *string) ([]byte, error) {
	if s == nil || strings.ToLower(*s) != *s {
		return nil, errors.New("missing or non-lowercase hex field")
	}
	return hex.DecodeString(*s)
}
func prefixEnd(k []byte) []byte {
	b := bytes.Clone(k)
	for i := len(b) - 1; i >= 0; i-- {
		if b[i] != 255 {
			b[i]++
			return b[:i+1]
		}
	}
	return nil
}
func parseOperation(line []byte) (op operation, err error) {
	var raw rawOperation
	dec := json.NewDecoder(bytes.NewReader(line))
	dec.DisallowUnknownFields()
	if err = dec.Decode(&raw); err != nil {
		return op, err
	}
	if dec.Decode(new(any)) != io.EOF {
		return op, errors.New("trailing JSON data")
	}
	op.kind = raw.Op
	op.limit = raw.Limit
	bad := errors.New("wrong fields or sizes for operation")
	switch raw.Op {
	case "write":
		if len(raw.Items) == 0 || raw.K != nil || raw.Start != nil || raw.End != nil || raw.Prefix != nil || raw.Limit != 0 {
			return op, bad
		}
		op.items = make([]kv.Op, len(raw.Items))
		for i, item := range raw.Items {
			if (item.V != nil) == item.Del {
				return op, bad
			}
			op.items[i].Key, err = decodeHex(item.K)
			if err != nil {
				return op, err
			}
			op.items[i].Delete = item.Del
			if !item.Del {
				op.items[i].Value, err = decodeHex(item.V)
				if err != nil {
					return op, err
				}
			}
		}
	case "get":
		if raw.Items != nil || raw.Start != nil || raw.End != nil || raw.Prefix != nil || raw.Limit != 0 {
			return op, bad
		}
		op.key, err = decodeHex(raw.K)
	case "prefix":
		if raw.Items != nil || raw.K != nil || raw.Start != nil || raw.End != nil || raw.Limit < 1 {
			return op, bad
		}
		op.start, err = decodeHex(raw.Prefix)
		if err == nil {
			op.end = prefixEnd(op.start)
		}
	case "range":
		if raw.Items != nil || raw.K != nil || raw.Prefix != nil || raw.Limit < 1 {
			return op, bad
		}
		op.start, err = decodeHex(raw.Start)
		if err == nil && raw.End != nil {
			op.end, err = decodeHex(raw.End)
		}
	default:
		return op, fmt.Errorf("unknown operation %q", raw.Op)
	}
	return op, err
}

type Generator struct {
	Path, Profile                       string
	Keys, Ops, Batch, ValueBytes, Limit int
	Seed                                int64
}

func (g Generator) generate() error {
	if g.Path == "" || g.Keys < 1 || g.Keys > 1<<30 || g.Ops < 0 || g.Ops > 1<<30 ||
		g.Batch < 1 || g.Batch > 65536 || g.ValueBytes < 0 || g.ValueBytes > 1<<22 ||
		g.Limit < 1 || int64(g.Batch)*(int64(g.ValueBytes)*2+64) > traceLineLimit-256 {
		return errors.New("invalid generator parameters")
	}
	switch g.Profile {
	case "mixed", "read", "write", "hot", "phases", "overwrite", "scan", "refresh", "rotating", "shifting":
	default:
		return fmt.Errorf("unsupported profile %q", g.Profile)
	}
	f, err := os.OpenFile(g.Path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	defer f.Close()
	buf := bufio.NewWriterSize(f, 128<<10)
	enc := json.NewEncoder(buf)
	rng := rand.New(rand.NewSource(g.Seed))
	key := func(id int) string {
		var k [9]byte
		k[0] = byte(id % 16)
		binary.BigEndian.PutUint64(k[1:], uint64(id))
		return hex.EncodeToString(k[:])
	}
	value := func() string {
		v := make([]byte, g.ValueBytes)
		rng.Read(v)
		return hex.EncodeToString(v)
	}
	emit := func(items []map[string]any) error {
		return enc.Encode(map[string]any{"op": "write", "items": items})
	}
	for first := 0; first < g.Keys; first += g.Batch {
		items := make([]map[string]any, 0, g.Batch)
		for id := first; id < min(first+g.Batch, g.Keys); id++ {
			items = append(items, map[string]any{"k": key(id), "v": value()})
		}
		if err = emit(items); err != nil {
			return err
		}
	}
	updates := 0
	for step := 0; step < g.Ops; step++ {
		width, offset := g.Keys, 0
		if g.Profile == "rotating" || g.Profile == "shifting" {
			width = max(1, g.Keys/24)
			offset = ((step / max(1, g.Ops/8)) * width) % g.Keys
		}
		choose := func() int {
			if g.Profile == "rotating" || g.Profile == "shifting" {
				if rng.Intn(10) < 9 {
					return (offset + rng.Intn(width)) % g.Keys
				}
			}
			if g.Profile == "hot" && rng.Intn(100) < 90 {
				width := max(1, g.Keys/32)
				return ((step/max(1, g.Ops/8))*width + rng.Intn(width)) % g.Keys
			}
			return rng.Intn(g.Keys)
		}
		p := rng.Intn(100)
		// Bucket order: write, get, range, prefix.
		switch g.Profile {
		case "read":
			p = 20 + rng.Intn(55)
		case "refresh", "rotating":
			// One fixed-size write batch per eight operations. Cycle
			// through all hot keys and leave a mixed foreground between.
			if step%8 == 0 {
				p = 0
			} else {
				p = 20 + rng.Intn(80)
			}
		case "shifting":
			if step%32 == 0 {
				p = 0
			} else {
				p = 20 + rng.Intn(55)
			}
		case "write", "overwrite":
			p = 0
		case "scan":
			p = 75 + rng.Intn(25)
		case "phases":
			switch step * 4 / g.Ops {
			case 0:
				p = 0
			case 1:
				p = 20 + rng.Intn(55)
			case 3:
				p = 75 + rng.Intn(25)
			}
		}
		switch {
		case p < 20:
			items := make([]map[string]any, 0, g.Batch)
			for j := 0; j < g.Batch; j++ {
				id := choose()
				if g.Profile == "refresh" || g.Profile == "rotating" || g.Profile == "shifting" {
					id = (offset + updates%width) % g.Keys
					updates++
				}
				if g.Profile == "overwrite" {
					id %= max(1, g.Keys/128)
				}
				x := map[string]any{"k": key(id)}
				if rng.Intn(8) == 0 {
					x["del"] = true
				} else {
					x["v"] = value()
				}
				items = append(items, x)
			}
			err = emit(items)
		case p < 75:
			id := choose()
			if rng.Intn(10) == 0 {
				id += g.Keys
			}
			err = enc.Encode(map[string]any{"op": "get", "k": key(id)})
		case p < 88:
			id := choose()
			end := id + 16*g.Limit
			err = enc.Encode(map[string]any{"op": "range", "start": key(id), "end": key(end), "limit": g.Limit})
		default:
			err = enc.Encode(map[string]any{"op": "prefix", "prefix": key(choose())[:2], "limit": g.Limit})
		}
		if err != nil {
			return err
		}
	}
	if err = buf.Flush(); err != nil {
		return err
	}
	return f.Close()
}
