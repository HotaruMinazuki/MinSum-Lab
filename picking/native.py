"""Synchronous RocksDB C API test for separated update ranges. No existing DB is opened."""

import ctypes as C
import os
from pathlib import Path
import re

P = C.c_void_p
CHAR = C.c_char_p
U64 = C.c_uint64
I = C.c_int
U8 = C.c_ubyte
Z = C.c_size_t
ERR = C.POINTER(P)


def key(band, idx):
    return ("%04d/%06d" % (band, idx)).encode("ascii")


def value(band, idx, tick):
    return ("%04d/%06d/%08d" % (band, idx, tick)).encode("ascii").ljust(1024, b".")


class Library:
    def __init__(self, name):
        lib = Path(name).resolve(strict=True)
        if os.name == "nt":
            self.directory = os.add_dll_directory(str(lib.parent))
        self.dll = C.CDLL(str(lib))

        def bind(name, ret, *args):
            f = getattr(self.dll, "rocksdb_" + name)
            f.restype = ret
            f.argtypes = list(args)
            setattr(self, name, f)

        for opt in (
            "options",
            "writeoptions",
            "readoptions",
            "flushoptions",
            "wait_for_compact_options",
            "compactoptions",
        ):
            bind(opt + "_create", P)
            bind(opt + "_destroy", None, P)
        for name, ty in [
            ("create_if_missing", U8),
            ("paranoid_checks", U8),
            ("num_levels", I),
            ("write_buffer_size", Z),
            ("level0_file_num_compaction_trigger", I),
            ("level_compaction_dynamic_level_bytes", U8),
            ("target_file_size_base", U64),
            ("max_bytes_for_level_base", U64),
            ("compression", I),
            ("compaction_pri", I),
            ("ttl", U64),
            ("max_background_jobs", I),
        ]:
            bind("options_set_" + name, None, P, ty)
        bind("options_enable_statistics", None, P)
        bind("options_statistics_get_string", P, P)
        bind("flushoptions_set_wait", None, P, U8)
        bind("writeoptions_set_sync", None, P, U8)
        bind("compactoptions_set_bottommost_level_compaction", None, P, U8)
        bind("wait_for_compact_options_set_timeout", None, P, U64)
        bind("open", P, P, CHAR, ERR)
        bind("close", None, P)
        bind("free", None, P)
        bind("put", None, P, P, CHAR, Z, CHAR, Z, ERR)
        bind("get", P, P, P, CHAR, Z, C.POINTER(Z), ERR)
        bind("flush", None, P, P, ERR)
        bind("wait_for_compact", None, P, P, ERR)
        bind("compact_range_opt", None, P, P, CHAR, Z, CHAR, Z)
        bind("livefiles", P, P)
        bind("livefiles_destroy", None, P)
        bind("livefiles_count", I, P)
        bind("livefiles_name", CHAR, P, I)
        bind("livefiles_level", I, P, I)
        bind("livefiles_size", Z, P, I)
        bind("livefiles_entries", U64, P, I)
        for side in ("smallestkey", "largestkey"):
            bind("livefiles_" + side, P, P, I, C.POINTER(Z))

    def checked(self, f, *args):
        err = P()
        ret = f(*args, C.byref(err))
        if err.value:
            msg = C.string_at(err).decode(errors="replace")
            self.free(err)
            raise RuntimeError(msg)
        return ret


class DB:
    def __init__(self, lib, path, budget, pri=3):
        self.lib = r = lib
        self.handles = {}
        for opt in (
            "options",
            "writeoptions",
            "readoptions",
            "flushoptions",
            "wait_for_compact_options",
            "compactoptions",
        ):
            self.handles[opt] = getattr(r, opt + "_create")()
            setattr(self, opt, self.handles[opt])
        for name, arg in dict(
            create_if_missing=1,
            paranoid_checks=1,
            num_levels=3,
            write_buffer_size=4 << 20,
            level0_file_num_compaction_trigger=1,
            level_compaction_dynamic_level_bytes=0,
            target_file_size_base=2 << 20,
            max_bytes_for_level_base=budget,
            compression=0,
            compaction_pri=pri,
            ttl=0,
            max_background_jobs=2,
        ).items():
            getattr(r, "options_set_" + name)(self.options, arg)
        r.options_enable_statistics(self.options)
        r.flushoptions_set_wait(self.flushoptions, 1)
        r.writeoptions_set_sync(self.writeoptions, 0)
        r.wait_for_compact_options_set_timeout(self.wait_for_compact_options, 30000000)
        r.compactoptions_set_bottommost_level_compaction(self.compactoptions, 0)
        self.db = r.checked(r.open, self.options, os.fsencode(path))

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.lib.close(self.db)
        for opt, handle in reversed(list(self.handles.items())):
            getattr(self.lib, opt + "_destroy")(handle)

    def wait(self):
        r = self.lib
        r.checked(r.wait_for_compact, self.db, self.wait_for_compact_options)

    def update(self, band, count, tick):
        r = self.lib
        for idx in range(count):
            k, v = key(band, idx), value(band, idx, tick)
            r.checked(r.put, self.db, self.writeoptions, k, len(k), v, len(v))
        r.checked(r.flush, self.db, self.flushoptions)
        self.wait()

    def verify(self, sizes, ticks, width):
        r = self.lib
        for band, size in enumerate(sizes):
            for idx in range(size):
                k = key(band, idx)
                n = Z()
                buf = r.checked(r.get, self.db, self.readoptions, k, len(k), C.byref(n))
                if not buf:
                    raise AssertionError(("missing", band, idx))
                try:
                    v = C.string_at(buf, n.value)
                finally:
                    r.free(buf)
                if v != value(band, idx, ticks[band] if idx < width else 0):
                    raise AssertionError(("value mismatch", band, idx))

    def drain(self, band):
        lo, hi = key(band, 0), key(band, 999999)
        self.lib.compact_range_opt(self.db, self.compactoptions, lo, len(lo), hi, len(hi))
        self.wait()

    def files(self):
        r = self.lib
        files = r.livefiles(self.db)
        try:
            rows = []
            for i in range(r.livefiles_count(files)):

                def side(f):
                    n = Z()
                    return C.string_at(f(files, i, C.byref(n)), n.value).decode("ascii")

                first, last = side(r.livefiles_smallestkey), side(r.livefiles_largestkey)
                rows.append(
                    (
                        r.livefiles_level(files, i),
                        int(first[:4]),
                        int(last[:4]),
                        r.livefiles_size(files, i),
                        r.livefiles_entries(files, i),
                        r.livefiles_name(files, i).decode("ascii"),
                    )
                )
            return sorted(rows)
        finally:
            r.livefiles_destroy(files)

    def stats(self):
        r = self.lib
        buf = r.options_statistics_get_string(self.options)
        try:
            msg = C.string_at(buf).decode("ascii")
        finally:
            r.free(buf)

        def counter(name):
            match = re.search(
                r"^rocksdb\." + re.escape(name) + r"\s+COUNT\s*:\s*(\d+)", msg, re.M
            )
            if not match:
                raise ValueError(name)
            return int(match[1])

        return tuple(
            counter(name)
            for name in (
                "flush.write.bytes",
                "compact.write.bytes",
                "compact.read.bytes",
                "wal.bytes",
            )
        )
