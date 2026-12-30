"""Run isolated engine processes, validate against a sorted map, sample the local disk.
Start in MinSum-Lab. No removal or overwriting. Only new directories are accepted.
"""
from pathlib import Path
from datetime import datetime, timezone
from time import perf_counter_ns
import sys
import os
import json
import hashlib
import platform
import argparse
import subprocess
import shutil

import psutil

ROOT = Path(__file__).resolve().parents[1]
TRACE = ROOT/"tmp"/"bench-data"
BASE = ROOT/"evaluation"
BIN = TRACE/os.getenv("MSKV_BENCH_BINARY","mskvbench.exe" if os.name=="nt" else "mskvbench")
PLANS = {
    "heads_check": [("refresh",512,768,16,128,16),("rotating",2048,1120,16,128,16)],
    "heads": [("refresh",4096,98304,32,256,16),("rotating",98304,65536,32,256,16)],
    "index": [("read",98304,131072,64,256,16),("shifting",98304,131072,32,256,16)],
    "quick_index": [("read",32768,65536,64,256,16),("refresh",2048,32768,32,256,16)],
    "check": [("smoke",0,0,0,0,0)],
    "pilot": [("phases",6144,3200,16,256,16),("hot",8192,2500,16,192,24)],
    "study": [("phases",24576,12288,16,256,16),("hot",32768,12288,16,192,24),
              ("read",65536,16384,64,256,16),("scan",32768,4096,32,256,32),
              ("write",16384,3072,32,256,16),("overwrite",16384,3072,32,256,16)],
    "extended": [("phases",65536,49152,32,256,32)],
    "outofcore": [("read",393216,65536,128,384,16),("scan",393216,8192,128,384,48)],
    "steady": [("mixed",65536,147456,16,192,16)],
    "sustained": [("mixed",98304,524288,16,192,24)],
    "locality": [("hot",65536,40960,16,192,24),("mixed",65536,36864,16,192,16)],
    "memory": [("read",393216,65536,128,384,16)],
    "moving": [("hot",131072,65536,16,224,32)],
    "sweep": [("phases",32768,12288,32,256,16),("read",65536,24576,64,256,16)],
}


def dump(path,record):
    with path.open("x",encoding="utf8") as f:
        json.dump(record,f,indent=2,sort_keys=True,ensure_ascii=False)
        f.write("\n")


def physical_files(root):
    vals = [p for p in root.rglob("*") if p.is_file()]
    if os.name=="nt":
        import ctypes as c
        fn = c.WinDLL("kernel32",use_last_error=True).GetCompressedFileSizeW
        fn.argtypes = [c.c_wchar_p,c.POINTER(c.c_uint32)]
        fn.restype = c.c_uint32
        def size(x):
            hi = c.c_uint32()
            low = fn(str(x),c.byref(hi))
            if low == 0xffff_ffff and c.get_last_error():
                raise c.WinError(c.get_last_error())
            return hi.value*(1<<32)+low
    else:
        def size(x):
            return x.stat().st_blocks*512
    return dict(post_verify_allocated_bytes=sum(map(size,vals)),post_verify_files=len(vals),
                post_verify_file_lengths=sum(p.stat().st_size for p in vals))


def totals(device):
    counters = psutil.disk_io_counters(perdisk=True)
    return counters[device]._asdict() if device else {}


def checksum(file):
    with file.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan",choices=PLANS,default="check")
    parser.add_argument("--name",required=True)
    parser.add_argument("--device",default="")
    parser.add_argument("--repeat",type=int,default=1)
    parser.add_argument("--ws-mib",type=int,default=0,help="Windows per-process hard working set; 0 leaves OS settings untouched")
    parser.add_argument("--map-mib",type=int,default=256,help="LMDB address space, not RAM budget")
    parser.add_argument("--sample-every",type=int,default=0)
    parser.add_argument("--unit",type=int,default=32<<10)
    parser.add_argument("--engines",nargs="+",default=["mskv.adaptive","pebble","lmdb","rocksdb"])
    args = parser.parse_args()
    assert args.repeat>0 and args.name and Path(args.name).name==args.name and args.name not in (".","..")
    assert len(set(args.engines)) == len(args.engines)
    for mode in args.engines:
        if not (mode in ("pebble","lmdb","rocksdb","lmdb-native","rocks-native") or (mode.startswith("mskv.") and mode[5:].replace("-","").isalnum())):
            raise ValueError(mode)
    assert BIN.is_file(),BIN
    device = args.device
    if device:
        totals(device)
    res = BASE / "logs" / args.name
    target = TRACE / args.name
    if target.exists() or res.exists():
        raise FileExistsError("pick a fresh --name")
    target.mkdir(parents=True)
    res.mkdir(parents=True)
    env=os.environ.copy()
    env["GOMAXPROCS"]="4"
    plans=PLANS[args.plan]
    os.chdir(ROOT)
    def run(cmd,log):
        with (res/"commands.txt").open("a",encoding="utf8") as f:
            f.write(subprocess.list2cmdline(list(map(str,cmd))).replace(str(ROOT),".")+"\n")
        with (res/log).open("x",encoding="utf8") as f:
            subprocess.run(cmd,env=env,check=True,stderr=f,stdout=subprocess.DEVNULL)
    dump(res/"manifest.json",dict(start_utc=datetime.now(timezone.utc).isoformat(),
         platform=platform.platform(),python=platform.python_version(),psutil=psutil.__version__,
         system_ram_bytes=psutil.virtual_memory().total,cpus=psutil.cpu_count(),
         scope="whole physical drive, child process from launch to exit, all OS workloads included",
         device=device or None,plan=plans,seed=20261230,
         executable_sha256=checksum(BIN),python_adapter_sha256=checksum(BASE/"replay.py"),
         source={str(p.relative_to(ROOT)):checksum(p) for sub in ["engine","bench"]
                  for p in sorted((ROOT/sub).glob("*.go")) if not p.stem.endswith("_test")},
         repeats=args.repeat,engines=args.engines,working_set_mib=args.ws_mib,
         sample_every=args.sample_every,lmdb_map_mib=args.map_mib,unit=args.unit,
         runner_sha256=checksum(Path(__file__))))
    for name,keys,ops,batch,value,limit in plans:
        if shutil.disk_usage(target).free < 4<<30:
            raise RuntimeError("insufficient spare space")
        trace=BASE/"smoke.jsonl" if not ops else target/(name+".jsonl")
        if ops:
            run([BIN,"generate","-trace",trace,"-profile",name,"-keys",str(keys),
                 "-ops",str(ops),"-batch",str(batch),"-value",str(value),"-limit",str(limit),
                 "-seed","20261230"],name+".generate.txt")
        oracle=res/(name+".oracle.json")
        run([BIN,"run","-engine","oracle","-trace",trace,"-out",oracle],name+".oracle.txt")
        for rep in range(args.repeat):
            ordered = args.engines[:]
            shift = (rep + plans.index((name,keys,ops,batch,value,limit))) % len(ordered)
            ordered = ordered[shift:]+ordered[:shift]
            if rep%2:
                ordered.reverse()
            reports=[oracle]
            for engine in ordered:
                key = f"{name}.{rep}.{engine}"
                out = res/(key+".json")
                db = target/key
                if engine in ("lmdb","rocksdb"):
                    cmd = [sys.executable,"-B",BASE/"replay.py","--engine",engine,"--trace",trace,"--db",db,"--output",out]
                    cmd.extend(["--map-size",str(args.map_mib<<20),"--ws-mib",str(args.ws_mib),"--sample-every",str(args.sample_every)])
                else:
                    name_parts = engine.split(".")
                    cmd = [BIN,"run","-engine",name_parts[0],"-trace",trace,"-db",db,"-out",out]
                    if engine=="lmdb-native":
                        cmd.extend(["-map-mib",str(args.map_mib)])
                    if len(name_parts)>1:
                        cmd.extend(["-policy",name_parts[1]])
                    cmd.extend(["-ws-mib",str(args.ws_mib),"-sample-every",str(args.sample_every),"-unit",str(args.unit)])
                print("start",key,datetime.now(timezone.utc).isoformat(),flush=True)
                before=totals(device)
                start=perf_counter_ns()
                run(cmd,key+".txt")
                elapsed=perf_counter_ns()-start
                after=totals(device)
                disk={k:after[k]-v for k,v in before.items()}
                dump(res/(key+".device.json"),dict(disk=disk,device=device or None,process_elapsed_ns=elapsed,
                    **physical_files(db)))
                reports.append(out)
                run([BIN,"compare","-out",res/(key+".match.json"),oracle,out],key+".match.txt")
                result=json.loads(out.read_text(encoding="utf8"))
                if args.ws_mib and result["hard_working_set_bytes"]!=args.ws_mib<<20:
                    raise RuntimeError("worker did not confirm the common cap")
                if args.sample_every and result["windows"][-1]["through"]!=result["operations"]:
                    raise RuntimeError("wrong sampling interval")
                if result["engine"]=="mskv":
                    m=result["engine_metrics"]
                    if m.get("BackgroundError") or m.get("CleanupError"):
                        raise RuntimeError(m)
                print("verified",key,result["operations"],result["state_keys"],
                      "elapsed_ms",round(result["elapsed_ns"]/1e6,1),flush=True)
            run([BIN,"compare","-out",res/f"{name}.{rep}.matched.json",*reports],
                f"{name}.{rep}.compare.txt")


if __name__=="__main__":
    main()
