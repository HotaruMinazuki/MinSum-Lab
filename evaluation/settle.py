"""Reopen isolated copies of completed trials, probe, compact to one run and verify again."""
from pathlib import Path
from statistics import median
import argparse
import csv
import json
import os
import shutil
import subprocess

from run_suite import BASE, TRACE, dump, checksum


def load(path):
    return json.loads(path.read_text(encoding="utf8"))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--source", default="churn_heads")
    parser.add_argument("--name", default="churn_drain")
    parser.add_argument("--profile", default="rotating")
    parser.add_argument("--aggregate", action="store_true")
    args=parser.parse_args()
    for name in (args.source,args.name,args.profile):
        if name in {"",".",".."} or Path(name).name!=name:
            raise ValueError("use plain directory and profile names")
    old=BASE/"logs"/args.source
    dest=BASE/"logs"/args.name
    original=load(old/"manifest.json")
    profile=args.profile
    plan,=[p for p in original["plan"] if p[0]==profile]
    n=plan[1]
    modes=original["engines"]
    if any(not key.startswith("mskv.") for key in modes):
        raise ValueError("this comparison settles MSKV policies only")
    if not args.aggregate:
        exe=TRACE/os.getenv("MSKV_SETTLE_BINARY", "settle.exe" if os.name=="nt" else "settle")
        temp=TRACE/args.name
        if temp.exists() or dest.exists():
            raise FileExistsError("choose a new name")
        temp.mkdir()
        dest.mkdir()
        dump(dest/"manifest.json",dict(source=args.source,profile=profile,working_set_mib=original["working_set_mib"],
              original_manifest_sha256=checksum(old/"manifest.json"),binary_sha256=checksum(exe),
              go_sha256=checksum(BASE.parent/"bench"/"settle.go"),script_sha256=checksum(Path(__file__))))
    audit=load(dest/"manifest.json")
    if audit["original_manifest_sha256"]!=checksum(old/"manifest.json") or audit["profile"]!=profile:
        raise ValueError("wrong input run or profile")
    oracle=load(old/f"{profile}.oracle.json")
    reports=[]
    probes=set()
    for rep in range(original["repeats"]):
        order=modes[rep:]+modes[:rep]
        if rep%2:
            order.reverse()
        for mode in order:
            trial=f"{profile}.{rep}.{mode}"
            final=load(old/(trial+".json"))
            s=final["engine_metrics"]
            if s["Merging"] or s["BackgroundError"] or s["CleanupError"]:
                raise RuntimeError("not quiescent at measured endpoint: "+trial)
            path=dest/(trial+".json")
            if not args.aggregate:
                if shutil.disk_usage(temp).free<4<<30:
                    raise RuntimeError("insufficient space for probe snapshots")
                subprocess.run([exe,"settle","-source",TRACE/args.source/trial,"-copy",temp/trial,
                    "-expected",oracle["state_sha256"],"-keys",str(n),
                    "-ws-mib",str(original["working_set_mib"]),"-out",path],check=True)
            r=load(path)
            a,b=r["before"],r["after"]
            if (r["hard_working_set_bytes"]!=original["working_set_mib"]<<20 or
                a["runs"]!=s["Runs"] or a["live_run_bytes"]!=s["LiveRunBytes"] or
                a["wal_bytes"]!=s["WALSize"] or b["runs"]!=1 or b["wal_bytes"]!=0):
                raise AssertionError((trial, "noncomparable end state", a, b))
            for v in (a,b):
                if v["state_sha256"]!=oracle["state_sha256"] or v["state_keys"]!=oracle["state_keys"]:
                    raise AssertionError(trial+" final state mismatch")
                probes.add(v["gets_sha256"])
                if v["get_ns"]["count"]!=n or sum(v["get_ns"]["hist"])!=n:
                    raise AssertionError("get count mismatch")
            base=s["WALBytes"]+s["FlushBytes"]+s["MergeBytes"]
            tail=r["drain_flush_bytes"]+r["drain_merge_bytes"]
            row=dict(engine=mode,trial=rep,run_count=a["runs"],live_bytes=a["live_run_bytes"],
                     before_merge_bytes=s["MergeBytes"],after_merge_bytes=s["MergeBytes"]+r["drain_merge_bytes"],
                     before_writes=base,tail_writes=tail,after_writes=base+tail,
                     after_merge_read=s["MergeReadBytes"]+r["drain_merge_input"],
                     after_amplification=(base+tail)/final["write_bytes"],
                     drain_ms=r["drain_ns"]/1e6,drain_process_write_bytes=r["drain_process_write_bytes"],
                     after_run_bytes=b["live_run_bytes"],peak_rss_bytes=r["peak_rss_bytes"])
            for name,v in zip(("pre","post"),(a,b)):
                row.update({name+"_get_s":n*1e9/v["get_ns"]["sum"],
                            name+"_probes":v["probes"]/n,name+"_scan_digest_ms":v["scan_with_digest_ns"]/1e6})
                for p in ("p50","p95","p99","p999"):
                    row[name+"_get_"+p+"_us"]=v["get_ns"][p]/1000
            reports.append(row)
            print("verified",trial,row["run_count"],row["after_merge_bytes"],flush=True)
    if len(probes)!=1:
        raise AssertionError("inconsistent point results among strategies")
    summary=[]
    for mode in modes:
        group=[r for r in reports if r["engine"]==mode]
        summary.append(dict(engine=mode,trials=len(group),**{
            k:median(x[k] for x in group) for k in group[0] if k not in ("engine","trial")}))
    folder=BASE/args.name
    folder.mkdir(exist_ok=True)
    for name,rows in (("runs",reports),("medians",summary)):
        with (folder/(name+".csv")).open("w",encoding="utf8",newline="") as f:
            writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    print("point result",probes.pop(),"verified on",len(reports)*2*n,"gets")


if __name__=="__main__":
    main()
