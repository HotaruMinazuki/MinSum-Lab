//go:build nativebench && windows && amd64 && cgo

package main

/*
#cgo CFLAGS: -I${SRCDIR}/../tmp/native-kit/lmdb -I${SRCDIR}/../tmp/native-kit/include -DROCKSDB_DLL
#cgo LDFLAGS: -L${SRCDIR}/../tmp/native-kit/lib -lrocksdb-shared -llmdb -ladvapi32
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <lmdb.h>
#include <rocksdb/c.h>

// Packed writes keep both the C transaction and every input pointer
// within a single call. The buffer is owned by Go. Integer fields are
// little endian on this x86-64 target.
typedef struct {
  rocksdb_t *rocks;
  rocksdb_readoptions_t *ro;
  rocksdb_writeoptions_t *wo;
  MDB_env *env;
  MDB_dbi dbi;
} database;

static int lm_open(database *db, const char *path, size_t bytes) {
  int rc = mdb_env_create(&db->env);
  if (rc) { db->env=NULL; return rc; }
  if ((rc=mdb_env_set_mapsize(db->env,bytes))) return rc;
  if ((rc=mdb_env_open(db->env,path,MDB_NOTLS,0600))) return rc;
  MDB_txn *txn;
  if ((rc=mdb_txn_begin(db->env,NULL,0,&txn))) return rc;
  if ((rc=mdb_dbi_open(txn,NULL,0,&db->dbi))) {
    mdb_txn_abort(txn);
    return rc;
  }
  return mdb_txn_commit(txn);
}
static int native_write(database *db, unsigned char *buf, size_t size, char **err) {
  int rc=0;
  MDB_txn *txn=NULL;
  rocksdb_writebatch_t *batch=NULL;
  if (db->rocks) batch=rocksdb_writebatch_create();
  else if ((rc=mdb_txn_begin(db->env,NULL,0,&txn))) return rc;
  while (size) {
    if (size<9) { rc=-1; break; }
    uint32_t nk,nv;
    memcpy(&nk,buf,4); memcpy(&nv,buf+4,4);
    int del=buf[8];
    buf+=9; size-=9;
    if ((size_t)nk+nv>size) { rc=-1; break; }
    if (batch) {
      if (del) rocksdb_writebatch_delete(batch,(char*)buf,nk);
      else rocksdb_writebatch_put(batch,(char*)buf,nk,(char*)buf+nk,nv);
    } else {
      MDB_val k={nk,buf}, v={nv,buf+nk};
      if (del) {
        rc=mdb_del(txn,db->dbi,&k,NULL);
        if (rc==MDB_NOTFOUND) rc=0;
      } else rc=mdb_put(txn,db->dbi,&k,&v,0);
      if (rc) break;
    }
    buf+=(size_t)nk+nv; size-=(size_t)nk+nv;
  }
  if (batch) {
    if (!rc) rocksdb_write(db->rocks,db->wo,batch,err);
    rocksdb_writebatch_destroy(batch);
  } else {
    if (rc) mdb_txn_abort(txn);
    else rc=mdb_txn_commit(txn);
  }
  return rc;
}

typedef struct {
  MDB_txn *txn;
  MDB_cursor *cursor;
  rocksdb_iterator_t *it;
  rocksdb_pinnableslice_t *pin;
  MDB_val k,v;
  int found;
} rowstate;

static void row_close(rowstate *s) {
  if (s->pin) rocksdb_pinnableslice_destroy(s->pin);
  if (s->it) rocksdb_iter_destroy(s->it);
  if (s->cursor) mdb_cursor_close(s->cursor);
  if (s->txn) mdb_txn_abort(s->txn);
  memset(s,0,sizeof(*s));
}

// LMDB read transactions use MDB_NOTLS. A single reader consumes them
// serially and may resume on a different Go runtime thread.
static int native_get(database *db, rowstate *s, char *key,size_t len,char **err) {
  if (db->rocks) {
    s->pin=rocksdb_get_pinned(db->rocks,db->ro,key,len,err);
    if (!*err && s->pin) {
      s->v.mv_data=(void*)rocksdb_pinnableslice_value(s->pin,&s->v.mv_size);
      s->found=1;
    }
    return 0;
  }
  MDB_txn *txn;
  int rc=mdb_txn_begin(db->env,NULL,MDB_RDONLY,&txn);
  if (rc) return rc;
  s->txn=txn;
  MDB_val k={len,key};
  rc=mdb_get(txn,db->dbi,&k,&s->v);
  s->found=(rc==0);
  return rc==MDB_NOTFOUND ? 0 : rc;
}

static int native_next(database *db,rowstate *s,int first,char *key,size_t len,char **err) {
  s->found=0;
  if (db->rocks) {
    if (first) {
      s->it=rocksdb_create_iterator(db->rocks,db->ro);
      if (len) rocksdb_iter_seek(s->it,key,len); else rocksdb_iter_seek_to_first(s->it);
    } else rocksdb_iter_next(s->it);
    if (!rocksdb_iter_valid(s->it)) { rocksdb_iter_get_error(s->it,err); return 0; }
    s->k.mv_data=(void*)rocksdb_iter_key(s->it,&s->k.mv_size);
    s->v.mv_data=(void*)rocksdb_iter_value(s->it,&s->v.mv_size);
    s->found=1;
    return 0;
  }
  int rc;
  MDB_cursor_op op=MDB_NEXT;
  if (first) {
    MDB_txn *txn;
    MDB_cursor *cursor;
    if ((rc=mdb_txn_begin(db->env,NULL,MDB_RDONLY,&txn))) return rc;
    s->txn=txn;
    if ((rc=mdb_cursor_open(txn,db->dbi,&cursor))) return rc;
    s->cursor=cursor;
    op=len ? MDB_SET_RANGE : MDB_FIRST;
  }
  // Use stack-local key input. Never retain a Go pointer after a miss.
  MDB_val k={len,key},v={0,NULL};
  rc=mdb_cursor_get(s->cursor,&k,&v,op);
  if (!rc) { s->k=k; s->v=v; s->found=1; }
  return rc==MDB_NOTFOUND ? 0 : rc;
}
*/
import "C"

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"unsafe"

	kv "minsumkv"
)

type native struct {
	db      *C.database
	rows    *C.rowstate
	options *C.rocksdb_options_t
	cache   *C.rocksdb_cache_t
	buf     []byte
	path    string
}

func init() {
	adapters["rocks-native"] = adapter{openNative, nativeOptions, "RocksDB C API (see engine_metrics.library)"}
	adapters["lmdb-native"] = adapter{openNative, nativeOptions, C.GoString(C.mdb_version(nil, nil, nil))}
}

func nativeOptions(c Config) map[string]any {
	if c.Engine == "lmdb-native" {
		return map[string]any{"single_client": true, "map_size": uint64(c.MapMiB) << 20, "sync": true, "metasync": true,
			"writemap": false, "map_async": false, "readahead": true, "lock": true, "notls": true}
	}
	return map[string]any{"single_client": true, "memtable_bytes": c.MemBytes, "per_buffer": c.MemBytes / 2,
		"buffers": 2, "cache_bytes": c.CacheBytes, "block_bytes": c.BlockBytes, "use_fsync": true,
		"sync": true, "wal": true, "statistics": true, "cache_index_and_filter_blocks": true, "max_background_jobs": 2}
}

func nativeError(rc C.int, msg *C.char) error {
	if msg != nil {
		s := C.GoString(msg)
		C.rocksdb_free(unsafe.Pointer(msg))
		return errors.New(s)
	}
	if rc == -1 {
		return errors.New("invalid internal write batch")
	}
	if rc != 0 {
		return fmt.Errorf("lmdb %d: %s", rc, C.GoString(C.mdb_strerror(rc)))
	}
	return nil
}

func openNative(c Config) (driver, error) {
	if err := os.MkdirAll(c.Path, 0700); err != nil {
		return nil, err
	}
	p := C.CString(c.Path)
	defer C.free(unsafe.Pointer(p))
	n := &native{path: c.Path, db: (*C.database)(C.calloc(1, C.sizeof_database)), rows: (*C.rowstate)(C.calloc(1, C.sizeof_rowstate))}
	if n.db == nil || n.rows == nil {
		n.close()
		return nil, errors.New("native handle allocation failed")
	}
	if c.Engine == "lmdb-native" {
		if c.MapMiB < 1 || c.MapMiB > 1<<22 {
			n.close()
			return nil, errors.New("invalid map size")
		}
		rc := C.lm_open(n.db, p, C.size_t(c.MapMiB)<<20)
		if rc != 0 {
			n.close()
			return nil, nativeError(rc, nil)
		}
		return n, nil
	}
	o := C.rocksdb_options_create()
	n.options = o
	C.rocksdb_options_set_create_if_missing(o, 1)
	C.rocksdb_options_set_write_buffer_size(o, C.size_t(c.MemBytes/2))
	C.rocksdb_options_set_max_write_buffer_number(o, 2)
	C.rocksdb_options_set_compression(o, 0)
	C.rocksdb_options_set_bottommost_compression(o, 0)
	C.rocksdb_options_set_use_fsync(o, 1)
	C.rocksdb_options_set_max_background_jobs(o, 2)
	C.rocksdb_options_enable_statistics(o)
	n.cache = C.rocksdb_cache_create_lru(C.size_t(c.CacheBytes))
	table := C.rocksdb_block_based_options_create()
	C.rocksdb_block_based_options_set_block_size(table, C.size_t(c.BlockBytes))
	C.rocksdb_block_based_options_set_block_cache(table, n.cache)
	C.rocksdb_block_based_options_set_cache_index_and_filter_blocks(table, 1)
	C.rocksdb_options_set_block_based_table_factory(o, table)
	C.rocksdb_block_based_options_destroy(table)
	var msg *C.char
	n.db.rocks = C.rocksdb_open(o, p, &msg)
	if err := nativeError(0, msg); err != nil {
		n.close()
		return nil, err
	}
	if n.db.rocks == nil {
		n.close()
		return nil, errors.New("nil RocksDB handle")
	}
	n.db.ro = C.rocksdb_readoptions_create()
	n.db.wo = C.rocksdb_writeoptions_create()
	C.rocksdb_writeoptions_set_sync(n.db.wo, 1)
	C.rocksdb_writeoptions_disable_WAL(n.db.wo, 0)
	return n, nil
}

func (n *native) close() error {
	if n.rows != nil {
		C.row_close(n.rows)
		C.free(unsafe.Pointer(n.rows))
		n.rows = nil
	}
	if d := n.db; d != nil {
		if d.env != nil {
			C.mdb_env_close(d.env)
		}
		if d.rocks != nil {
			C.rocksdb_close(d.rocks)
		}
		if d.ro != nil {
			C.rocksdb_readoptions_destroy(d.ro)
		}
		if d.wo != nil {
			C.rocksdb_writeoptions_destroy(d.wo)
		}
		C.free(unsafe.Pointer(d))
		n.db = nil
	}
	if n.options != nil {
		C.rocksdb_options_destroy(n.options)
		n.options = nil
	}
	if n.cache != nil {
		C.rocksdb_cache_destroy(n.cache)
		n.cache = nil
	}
	return nil
}

func (n *native) write(ops []kv.Op) error {
	b := n.buf[:0]
	for _, op := range ops {
		b = binary.LittleEndian.AppendUint32(b, uint32(len(op.Key)))
		b = binary.LittleEndian.AppendUint32(b, uint32(len(op.Value)))
		if op.Delete {
			b = append(b, 1)
		} else {
			b = append(b, 0)
		}
		b = append(b, op.Key...)
		b = append(b, op.Value...)
	}
	n.buf = b
	var msg *C.char
	rc := C.native_write(n.db, (*C.uchar)(unsafe.Pointer(unsafe.SliceData(b))), C.size_t(len(b)), &msg)
	return nativeError(rc, msg)
}

func rowBytes(v C.MDB_val) []byte {
	return unsafe.Slice((*byte)(v.mv_data), int(v.mv_size))
}

var emptyByte byte

func startPtr(b []byte) *C.char {
	if len(b) == 0 {
		return (*C.char)(unsafe.Pointer(&emptyByte))
	}
	return (*C.char)(unsafe.Pointer(unsafe.SliceData(b)))
}

func (n *native) get(k []byte) ([]pair, error) {
	var msg *C.char
	s := n.rows
	defer C.row_close(s)
	rc := C.native_get(n.db, s, startPtr(k), C.size_t(len(k)), &msg)
	if err := nativeError(rc, msg); err != nil {
		return nil, err
	}
	if s.found == 0 {
		return nil, nil
	}
	return []pair{{k, bytes.Clone(rowBytes(s.v))}}, nil
}

func (n *native) scan(a, b []byte, limit int, visit func([]byte, []byte)) error {
	s := n.rows
	defer C.row_close(s)
	first := C.int(1)
	for j := 0; limit < 0 || j < limit; j++ {
		var msg *C.char
		rc := C.native_next(n.db, s, first, startPtr(a), C.size_t(len(a)), &msg)
		if err := nativeError(rc, msg); err != nil {
			return err
		}
		first = 0
		if s.found == 0 {
			return nil
		}
		k := rowBytes(s.k)
		if b != nil && bytes.Compare(k, b) >= 0 {
			return nil
		}
		visit(bytes.Clone(k), bytes.Clone(rowBytes(s.v)))
	}
	return nil
}

func (n *native) metrics() any {
	m := map[string]any{}
	if n.db.env != nil {
		var stat C.MDB_stat
		var info C.MDB_envinfo
		if C.mdb_env_stat(n.db.env, &stat) == 0 && C.mdb_env_info(n.db.env, &info) == 0 {
			m["psize"] = uint64(stat.ms_psize)
			m["last_pgno"] = uint64(info.me_last_pgno)
			m["entries"] = uint64(stat.ms_entries)
			m["depth"] = uint64(stat.ms_depth)
			m["leaf_pages"] = uint64(stat.ms_leaf_pages)
			m["overflow_pages"] = uint64(stat.ms_overflow_pages)
			m["library"] = C.GoString(C.mdb_version(nil, nil, nil))
		}
		return m
	}
	m["cache_usage"] = uint64(C.rocksdb_cache_get_usage(n.cache))
	for _, key := range []string{"total-sst-files-size", "live-sst-files-size", "estimate-pending-compaction-bytes", "num-running-compactions", "num-running-flushes", "size-all-mem-tables"} {
		name := C.CString("rocksdb." + key)
		var result C.uint64_t
		if C.rocksdb_property_int(n.db.rocks, name, &result) == 0 {
			m[key] = uint64(result)
		}
		C.free(unsafe.Pointer(name))
	}
	s := C.rocksdb_options_statistics_get_string(n.options)
	if s != nil {
		for _, line := range strings.Split(C.GoString(s), "\n") {
			x := strings.Fields(line)
			if len(x) == 4 && x[1] == "COUNT" && x[2] == ":" {
				if value, err := strconv.ParseUint(x[3], 10, 64); err == nil {
					m[x[0]] = value
				}
			}
		}
		C.rocksdb_free(unsafe.Pointer(s))
	}
	f, err := os.Open(filepath.Join(n.path, "LOG"))
	if err == nil {
		defer f.Close()
		buf := make([]byte, 16<<10)
		l, _ := f.Read(buf)
		for _, line := range strings.Split(string(buf[:l]), "\n") {
			if _, after, ok := strings.Cut(line, "RocksDB version: "); ok {
				if parts := strings.Fields(after); len(parts) > 0 {
					m["library"] = parts[0]
				}
				break
			}
		}
	}
	return m
}
