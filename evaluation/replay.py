"""Single-process RocksDB + LMDB adapters for ../bench/protocol.md.

Each invocation requires a new database directory. User data is never removed.
"""
import argparse
import hashlib
import json
import os
import re
from importlib.metadata import version
from pathlib import Path
import struct
from time import perf_counter_ns as clock

import psutil


def set_process_limit(mib):
    """Only this benchmark process. Windows hard maximum, checked by the OS."""
    if os.name!="nt" or not 32<=mib<=32768:
        raise ValueError("this cap needs Windows and at least 32 MiB")
    import ctypes as c
    k=c.WinDLL("kernel32",use_last_error=True)
    k.GetCurrentProcess.restype=c.c_void_p
    p=k.GetCurrentProcess()
    get,setmax=k.GetProcessWorkingSetSizeEx,k.SetProcessWorkingSetSizeEx
    get.argtypes=[c.c_void_p,c.POINTER(c.c_size_t),c.POINTER(c.c_size_t),c.POINTER(c.c_uint32)]
    setmax.argtypes=[c.c_void_p,c.c_size_t,c.c_size_t,c.c_uint32]
    lo,hi,flags=c.c_size_t(),c.c_size_t(),c.c_uint32()
    def read_back():
        if not get(p,c.byref(lo),c.byref(hi),c.byref(flags)):
            raise c.WinError(c.get_last_error())
    read_back()
    if not setmax(p,lo.value,mib<<20,4):
        raise c.WinError(c.get_last_error())
    read_back()
    if not (flags.value & 4) or hi.value != mib<<20:
        raise RuntimeError("unverified process working set maximum")
    return hi.value


def successor(prefix):
    p = prefix.rstrip(b"\xff")
    return p[:-1] + bytes([p[-1] + 1]) if p else None


class Rocks:
    def __init__(self, path, args):
        import rocksdict as r
        self.r = r
        self.path = path
        self.version = "rocksdict " + version("rocksdict")
        self.options = dict(memtable_bytes=args.mem, per_buffer=args.mem // 2, buffers=2,
                            cache_bytes=args.cache, block_bytes=args.block,
                            use_fsync=True, sync=True, wal=True, raw=True, statistics=True)
        o = r.Options(raw_mode=True)
        o.create_if_missing(True)
        o.set_write_buffer_size(args.mem // 2)
        o.set_max_write_buffer_number(2)
        o.set_compression_type(r.DBCompressionType.none())
        o.set_bottommost_compression_type(r.DBCompressionType.none())
        o.set_use_fsync(True)
        o.enable_statistics()
        self.cache = r.Cache(args.cache)
        table = r.BlockBasedOptions()
        table.set_block_size(args.block)
        table.set_block_cache(self.cache)
        table.set_cache_index_and_filter_blocks(True)
        o.set_block_based_table_factory(table)
        self.opt = o
        self.wo = r.WriteOptions()
        self.wo.sync = True
        self.wo.disable_wal = False
        assert self.wo.sync and not self.wo.disable_wal

    def open(self):
        self.db = self.r.Rdict(str(self.path), self.opt)

    def close(self):
        self.db.close()
        self.db = None

    def write(self, items):
        b = self.r.WriteBatch(raw_mode=True)
        for k,v in items:
            if v is None:
                b.delete(k)
            else:
                b.put(k,v)
        self.db.write(b,self.wo)

    def get(self,k):
        v = self.db.get(k)
        return [] if v is None else [(k,v)]

    def stream(self,lo,hi,limit=None):
        it = self.db.iter()
        try:
            it.seek(lo)
            while it.valid():
                k = it.key()
                if hi is not None and k >= hi:
                    break
                yield k,it.value()
                if limit is not None:
                    limit -= 1
                    if limit == 0:
                        break
                it.next()
            it.status()
        finally:
            del it

    def metrics(self):
        result = {"cache_usage": self.cache.get_usage(), "latest_seq": self.db.latest_sequence_number()}
        for k in ("total-sst-files-size","live-sst-files-size","estimate-pending-compaction-bytes",
                  "num-running-compactions","num-running-flushes","size-all-mem-tables"):
            result[k] = self.db.property_int_value("rocksdb."+k)
        for row in self.opt.get_statistics().splitlines():
            m = re.fullmatch(r"(\S+) COUNT : (\d+)",row.strip())
            if m and any(word in m[1] for word in ("compact.read","compact.write","bytes","sync","block.cache.hit","block.cache.miss","keys.written","keys.read","stall.micros")):
                result[m[1]] = int(m[2])
        log = self.path/"LOG"
        if log.is_file():
            m = re.search(r"RocksDB version: ([.\d]+)",log.read_text("utf-8",errors="replace"))
            if m:
                result["library"] = m[1]
        return result


class LMDB:
    def __init__(self,path,args):
        import lmdb
        self.lmdb = lmdb
        self.path = path
        self.version = "py-lmdb " + version("lmdb") + ", liblmdb " + ".".join(map(str,lmdb.version()))
        self.options = dict(sync=True, metasync=True, map_async=False, writemap=False,
                            map_size=args.map_size, readahead=True, subdir=True, lock=True)

    def open(self):
        self.db = self.lmdb.open(str(self.path),**self.options)
        flags = self.db.flags()
        assert flags["sync"] and flags["metasync"] and not flags["writemap"] and not flags["map_async"]

    def close(self):
        self.db.close()
        self.db = None

    def write(self,items):
        with self.db.begin(write=True) as txn:
            for k,v in items:
                if v is None:
                    txn.delete(k)
                else:
                    txn.put(k,v)

    def get(self,k):
        with self.db.begin() as txn:
            v = txn.get(k)
            return [] if v is None else [(k,v)]

    def stream(self,lo,hi,limit=None):
        with self.db.begin() as txn, txn.cursor() as c:
            valid = c.set_range(lo) if lo else c.first()
            while valid:
                k = c.key()
                if hi is not None and k >= hi:
                    break
                yield k,c.value()
                if limit is not None:
                    limit -= 1
                    if limit == 0:
                        break
                valid = c.next()

    def metrics(self):
        return {**self.db.info(),**self.db.stat()}


def u32(x):
    return struct.pack("<I",x)


def pair(digest,k,v):
    digest.update(u32(len(k)))
    digest.update(k)
    digest.update(u32(len(v)))
    digest.update(v)


def summarize(samples):
    seq = sorted(samples)
    n = len(seq)
    hist = [0]*65
    for x in seq:
        hist[x.bit_length()] += 1
    def p(i):
        return seq[(i*n-1)//1000]
    return dict(count=n,sum=sum(seq),min=seq[0],p50=p(500),p95=p(950),p99=p(990),
                p999=p(999),max=seq[-1],hist=hist)


def file_lengths(root):
    return sum(p.stat().st_size for p in root.rglob("*") if p.is_file())


def decode(row):
    op = row["op"]
    if op == "get":
        return op,bytes.fromhex(row["k"])
    if op == "write":
        data = [(bytes.fromhex(i["k"]),None if i.get("del") else bytes.fromhex(i["v"])) for i in row["items"]]
        if not data or any(not k for k,_ in data):
            raise ValueError("empty write/key")
        return op,data
    if op == "prefix":
        lo = bytes.fromhex(row["prefix"])
        hi = successor(lo)
    elif op == "range":
        lo = bytes.fromhex(row["start"])
        hi = None if row["end"] is None else bytes.fromhex(row["end"])
    else:
        raise ValueError(op)
    if not isinstance(row["limit"],int) or row["limit"] < 1:
        raise ValueError("limit must be positive")
    return op,(lo,hi,row["limit"])


def process_counts(proc):
    cpu = proc.cpu_times()
    io = proc.io_counters()
    return round((cpu.user+cpu.system)*1e9),io.read_bytes,io.write_bytes


def execute(args):
    cap=set_process_limit(args.ws_mib) if args.ws_mib else None
    path = args.db.resolve()
    path.mkdir(exist_ok=False,parents=True)
    adapter = (Rocks if args.engine == "rocksdb" else LMDB)(path,args)
    proc = psutil.Process()
    trace,reads,state = (hashlib.sha256() for _ in range(3))
    lat = {"all":[]}
    out = dict(schema="mskv-bench/v1",engine=args.engine,version=adapter.version,
               durability="sync-batch",compression="none",options=adapter.options,
               write_items=0,write_bytes=0,read_rows=0,state_keys=0,state_bytes=0)
    if cap:
        out["hard_working_set_bytes"]=cap
    t0 = clock()
    adapter.open()
    out["open_ns"] = clock()-t0
    try:
        stats0 = process_counts(proc)
        wall = clock()
        windows, offsets = [], {}
        def sample():
            actual=process_counts(proc)
            window=dict(through=len(lat["all"]),elapsed_ns=sum(lat["all"]),wall_ns=clock()-wall,
                        cpu_ns=actual[0]-stats0[0],process_read_bytes=actual[1]-stats0[1],
                        process_write_bytes=actual[2]-stats0[2],peak_rss_bytes=getattr(proc.memory_info(),"peak_wset",None),
                        write_bytes=out["write_bytes"],read_rows=out["read_rows"])
            for name,seq in lat.items():
                pos=offsets.get(name,0)
                if len(seq)>pos:
                    report=summarize(seq[pos:])
                    del report["hist"]
                    window[name]=report
                    offsets[name]=len(seq)
            windows.append(window)
        with args.trace.open("rb") as f:
            for line in f:
                if len(line)>16*(1<<20):
                    raise ValueError("overlong row")
                trace.update(line)
                op,data = decode(json.loads(line))
                if op == "write":
                    out["write_items"] += len(data)
                    out["write_bytes"] += sum(len(k)+len(v or b"") for k,v in data)
                start = clock()
                if op == "write":
                    adapter.write(data)
                elif op == "get":
                    rows = adapter.get(data)
                else:
                    rows = list(adapter.stream(*data))
                ns = clock()-start
                lat["all"].append(ns)
                lat.setdefault(op,[]).append(ns)
                if op!="write":
                    reads.update(u32(len(rows)))
                    out["read_rows"] += len(rows)
                    for k,v in rows:
                        pair(reads,k,v)
                    del rows
                if args.sample_every and not len(lat["all"])%args.sample_every:
                    sample()
        out["wall_ns"] = clock()-wall
        stats1 = process_counts(proc)
        if args.sample_every:
            if len(lat["all"])%args.sample_every:
                sample()
            out["windows"]=windows
        out["cpu_ns"],out["process_read_bytes"],out["process_write_bytes"] = [a-b for a,b in zip(stats1,stats0)]
        out["engine_metrics"] = adapter.metrics()
    finally:
        t0 = clock()
        adapter.close()
        out["close_ns"] = clock()-t0
    out["disk_bytes"] = file_lengths(path)
    start = clock()
    adapter.open()
    out["reopen_ns"] = clock()-start
    try:
        start = clock()
        for k,v in adapter.stream(b"",None):
            pair(state,k,v)
            out["state_keys"] += 1
            out["state_bytes"] += len(k)+len(v)
        out["verify_ns"] = clock()-start
    finally:
        adapter.close()
    out["operations"] = len(lat["all"])
    out["elapsed_ns"] = sum(lat["all"])
    out["peak_rss_bytes"] = getattr(proc.memory_info(),"peak_wset",None)
    out["trace_sha256"] = trace.hexdigest()
    out["reads_sha256"] = reads.hexdigest()
    out["state_sha256"] = state.hexdigest()
    out["latency_ns"] = {name:summarize(seq) for name,seq in lat.items() if seq}
    return out


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--engine",choices=["rocksdb","lmdb"],required=True)
    p.add_argument("--trace",type=Path,required=True)
    p.add_argument("--db",type=Path,required=True)
    p.add_argument("--output",type=Path)
    p.add_argument("--mem",type=int,default=4<<20)
    p.add_argument("--cache",type=int,default=8<<20)
    p.add_argument("--block",type=int,default=32<<10)
    p.add_argument("--map-size",type=int,default=256<<20)
    p.add_argument("--ws-mib",type=int,default=0)
    p.add_argument("--sample-every",type=int,default=0)
    args = p.parse_args()
    result = json.dumps(execute(args),sort_keys=True,indent=2)
    if args.output is None:
        print(result)
    else:
        args.output.write_text(result+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
