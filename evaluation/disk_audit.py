"""Independently measure allocated lengths of finished test DBs.

Windows FILE_STANDARD_INFO.AllocationSize includes allocation granularity.
The audit refuses missing files or a size change between benchmark and inspection.
"""
from pathlib import Path
import os
import json
import argparse

root = Path(__file__).resolve().parents[1]


if os.name == "nt":
    import ctypes as c
    import msvcrt

    class Info(c.Structure):
        _fields_ = [
            ("allocation",c.c_int64),("end",c.c_int64),("links",c.c_uint32),
            ("delete_pending",c.c_ubyte),("directory",c.c_ubyte),
        ]

    standard = c.WinDLL("kernel32",use_last_error=True).GetFileInformationByHandleEx
    standard.argtypes = [c.c_void_p,c.c_int,c.c_void_p,c.c_uint32]
    standard.restype = c.c_int

    def size(p):
        f = Info()
        with p.open("rb") as h:
            if not standard(msvcrt.get_osfhandle(h.fileno()),1,c.byref(f),c.sizeof(f)):
                raise c.WinError(c.get_last_error())
        assert f.end == p.stat().st_size and f.allocation >= 0 and not f.directory
        return f.allocation
else:
    def size(p):
        return p.stat().st_blocks * 512


def audit(group):
    src = root/"tmp"/"bench-data"/group
    logs = root/"evaluation"/"logs"/group
    assert src.is_dir() and logs.is_dir()
    result = {}
    for f in sorted(logs.glob("*.device.json")):
        k = f.name[:-len(".device.json")]
        known = json.loads(f.read_text(encoding="utf8"))
        names = sorted(x for x in (src/k).rglob("*") if x.is_file())
        assert len(names)==known["post_verify_files"]>0
        end = sum(x.stat().st_size for x in names)
        assert end==known["post_verify_file_lengths"]
        result[k]=dict(observed_files=len(names),file_lengths=end,
                       allocation_bytes=sum(map(size,names)))
    assert result
    record = dict(method="FileStandardInfo.AllocationSize" if os.name=="nt" else "st_blocks*512",
                  scope="post-reopen database files, excluding filesystem metadata and free space",
                  results=result)
    target = logs/"allocation.json"
    if target.exists():
        assert record == json.loads(target.read_text(encoding="utf8"))
    else:
        with target.open("x",encoding="utf8") as f:
            json.dump(record,f,indent=2,sort_keys=True)
            f.write("\n")
    print(group,len(result),"database directories")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("groups",nargs="+")
    for group in p.parse_args().groups:
        assert Path(group).name==group and group not in (".","..")
        audit(group)
