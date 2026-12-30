"""Audit and aggregate complete replay suites. Uses only Python's stdlib.

The inputs are archived run-level JSON. This script never invokes an engine
and never infers CPU, physical I/O or cache behavior from logical costs.
"""
import argparse
import json
import csv
from pathlib import Path
from collections import defaultdict
from statistics import median
from math import ceil

BASE = Path(__file__).resolve().parent
AGREE = ["schema","trace_sha256","state_sha256","reads_sha256","operations",
         "write_items","write_bytes","read_rows","state_keys","state_bytes"]
KINDS = ("all","write","get","range","prefix")
PERCENT = ("p50","p95","p99","p999","max")


def load(p):
    return json.loads(p.read_text(encoding="utf8"))


def div(a,b):
    return None if a is None or not b else a/b


def collect(group):
    root = BASE/"logs"/group
    manifest = load(root/"manifest.json")
    allocations = load(root/"allocation.json")["results"] if (root/"allocation.json").exists() else {}
    rows,lat,windows = [],[],[]
    for name,keys,ops,batch,value,limit in manifest["plan"]:
        expected = load(root/(name+".oracle.json"))
        if batch:
            assert expected["operations"] == ceil(keys/batch)+ops
        for rep in range(manifest["repeats"]):
            comparison = load(root/f"{name}.{rep}.matched.json")
            assert comparison["matched"] and all(expected[k]==comparison[k] for k in AGREE)
            for engine in manifest["engines"]:
                key = f"{name}.{rep}.{engine}"
                report = load(root/(key+".json"))
                metrics = report["engine_metrics"]
                d = load(root/(key+".device.json"))
                a = allocations.get(key,{})
                assert report["schema"]=="mskv-bench/v1"
                assert all(report[k]==expected[k] for k in AGREE),(key,"mismatch")
                assert report["durability"]=="sync-batch" and report["compression"]=="none"
                assert report["engine"] == engine.split(".")[0]
                if engine.startswith("mskv."):
                    assert report["options"]["policy"]==engine.split(".")[1]
                assert not metrics.get("BackgroundError") and not metrics.get("CleanupError")
                if manifest["working_set_mib"]:
                    assert report["hard_working_set_bytes"]==manifest["working_set_mib"]<<20
                l = report["latency_ns"]
                assert l["all"]["count"]==report["operations"]
                assert l["all"]["sum"]==report["elapsed_ns"]
                for k in ("count","sum"):
                    assert l["all"][k] == sum(v[k] for typ,v in l.items() if typ!="all")
                assert not set(l).difference(KINDS)
                ctx = dict(suite=group,profile=name,engine=engine,trial=rep)
                for typ in KINDS:
                    if typ not in l: continue
                    q = l[typ]
                    assert sum(q["hist"])==q["count"]
                    assert list(map(q.get,PERCENT))==sorted(map(q.get,PERCENT))
                    lat.append(dict(**ctx,operation=typ,count=q["count"],sum_ns=q["sum"],
                        rate_per_s=div(q["count"]*1e9,q["sum"]),
                        items_per_s=div(report["write_items"]*1e9,q["sum"]) if typ=="write" else None,
                        **{x+"_us":q[x]/1000 for x in PERCENT}))
                reads = l["all"]["count"]-l["write"]["count"]
                size = report["write_bytes"]
                state = report["state_bytes"]
                disk = d["disk"]
                proc = report["process_write_bytes"]
                m = metrics
                if engine in ("rocksdb","rocks-native"):
                    wal,flush,comp,inp = [m.get("rocksdb."+x) for x in (
                        "wal.bytes","flush.write.bytes","compact.write.bytes","compact.read.bytes")]
                    debt = m.get("estimate-pending-compaction-bytes")
                else:
                    wal,flush,comp,inp = (m.get(s) for s in ("WALBytes","FlushBytes","MergeBytes","MergeReadBytes"))
                    debt = m.get("MergeDebtEstimate")
                api_bytes = sum((wal,flush,comp)) if None not in (wal,flush,comp) else None
                info = {x:report[x] for x in ("operations","elapsed_ns","wall_ns","cpu_ns",
                    "peak_rss_bytes","process_read_bytes","process_write_bytes","disk_bytes","state_bytes",
                    "state_keys","read_rows","write_bytes","write_items","reopen_ns","verify_ns")}
                if a:
                    assert a["file_lengths"]==d["post_verify_file_lengths"]
                logical_pages = ((m["last_pgno"]+1)*m["psize"] if "last_pgno" in m else None)
                rows.append(dict(**ctx,**info,
                    loop_ops_per_s=report["operations"]*1e9/report["wall_ns"],
                    cpu_cores=div(report["cpu_ns"],report["wall_ns"]),
                    writes_per_payload_byte=div(proc,size),post_allocation_bytes=a.get("allocation_bytes"),
                    allocated_over_live=div(a.get("allocation_bytes"),state),
                    lmdb_highwater_bytes=logical_pages,
                    device_read_bytes=disk.get("read_bytes"),device_write_bytes=disk.get("write_bytes"),
                    device_read_count=disk.get("read_count"),device_write_count=disk.get("write_count"),
                    whole_disk_write_over_payload=div(disk.get("write_bytes"),size),
                    launch_exit_ns=d["process_elapsed_ns"],wal_bytes=wal,flush_bytes=flush,
                    merged_bytes=comp,merge_input_bytes=inp,engine_wal_flush_merge_over_payload=div(api_bytes,size),
                    debt_bytes_vendor=debt,cache_bytes_native=m.get("CacheBytes",m.get("cache_usage")),
                    point_probes_per_get=div(m.get("PointProbes"),m.get("Gets")),
                    scan_blocks_per_scan=div(m.get("ScanBlocks"),m.get("Scans")),
                    explicit_query_read_bytes=m.get("ReadBytes"),
                    mapped_request_bytes=m.get("MappedRequestBytes"),
                    # Logical byte requests, not misses or physical disk traffic.
                    application_query_read_bytes_per_read=div(
                        m["ReadBytes"]+m.get("MappedRequestBytes",0) if "ReadBytes" in m else None,reads),
                    filter_checks=m.get("FilterTests"),filter_skips=m.get("FilterSkips"),
                    filter_skip_fraction=div(m.get("FilterSkips"),m.get("FilterTests")),
                    low_cost_point_reads=m.get("LowCostPointReads"),
                    low_cost_get_fraction=div(m.get("LowCostPointReads"),m.get("Gets")),
                    directory_bytes=m.get("HeadBytes"),directory_peak_bytes=m.get("HeadPeakBytes"),
                    directory_reads=m.get("HeadReads"),tracked_keys=m.get("HeadKeys"),
                    directory_admissions=m.get("HeadAdmissions"),directory_evictions=m.get("HeadEvictions"),
                    directory_skips=m.get("HeadSkips"),directory_deferrals=m.get("HeadDeferrals"),
                    reclaimed_runs=m.get("ReclaimedRuns"),reclaimed_bytes=m.get("ReclaimedBytes"),
                    shadowed_rows=m.get("ShadowedRows"),shadowed_bytes=m.get("ShadowedBytes"),
                    shadow_lock_misses=m.get("ShadowLockMisses"),recent_holds=m.get("RecentHolds"),
                    base_holds=m.get("BaseHolds"),base_releases=m.get("BaseReleases"),
                    guarded_bytes_left=m.get("GuardBytesLeft"),
                    reclaimed_rows=m.get("ReclaimedRows"),merges=m.get("Merges"),flushes=m.get("Flushes"),
                    row_indexes=m.get("RowIndexes"),row_hits=m.get("RowHits"),row_skips=m.get("RowSkips"),
                    row_abstains=m.get("RowAbstains"),row_checks=m.get("RowChecks"),
                    row_hit_fraction=div(m.get("RowHits"),m.get("Gets")),
                    runs_last=m.get("Runs"),merge_temp_peak_bytes=m.get("PeakMergeBytes"),
                    forced_merges=m.get("ForcedMerges"),resets=m.get("Scheduling",{}).get("Resets")))
                prev = {}
                for j,w in enumerate(report.get("windows",[])):
                    def delta(k):
                        return w[k]-prev.get(k,0) if w.get(k) is not None else None
                    nb = delta("through")
                    assert nb==w["all"]["count"]
                    assert delta("elapsed_ns")==w["all"]["sum"]
                    assert sum(w.get(k,{}).get("count",0) for k in KINDS[1:]) == nb
                    compaction = w.get("compaction",{})
                    windows.append(dict(**ctx,window=j+1,first=w["through"]-nb+1,last=w["through"],
                        after_load=bool(batch and w["through"]-nb>=ceil(keys/batch)),
                        count=nb,elapsed_ns=delta("elapsed_ns"),wall_ns=delta("wall_ns"),
                        cpu_ns=delta("cpu_ns"),write_bytes=delta("write_bytes"),
                        proc_read_bytes=delta("process_read_bytes"),proc_write_bytes=delta("process_write_bytes"),
                        ops_s=div(nb*1e9,delta("elapsed_ns")),loop_ops_s=div(nb*1e9,delta("wall_ns")),
                        runs=compaction.get("runs"),total_merges=compaction.get("completed"),
                        **{k+"_count":w.get(k,{}).get("count",0) for k in KINDS[1:]},
                        **{k+"_"+p+"_us":w[k][p]/1000 if k in w else None
                            for k in KINDS for p in ("p50","p99","p999")}))
                    prev=w
                if manifest.get("sample_every"):
                    assert prev["through"]==report["operations"]
    if allocations:
        assert len(allocations)==len(rows)
    return rows,lat,windows


def group_medians(rows,keys):
    result = []
    buckets = defaultdict(list)
    for row in rows:
        buckets[tuple(row[k] for k in keys)].append(row)
    for ctx,vals in buckets.items():
        output = dict(zip(keys,ctx),trials=len(vals))
        for field in vals[0]:
            if field in keys or field=="trial":
                continue
            data=[v[field] for v in vals if v[field] is not None]
            output[field]=median(data) if data else None
            if field in ("rate_per_s","wall_ns","p99_us","p999_us","device_write_bytes"):
                output[field+"_min"]=min(data) if data else None
                output[field+"_max"]=max(data) if data else None
        result.append(output)
    return result


def main():
    a=argparse.ArgumentParser()
    a.add_argument("suites",nargs="*",default=["uniform_study","uniform_ooc","uniform_steady"])
    a.add_argument("--out",type=Path,default=BASE/"tables")
    args=a.parse_args()
    assert len(set(args.suites))==len(args.suites)
    stats,lat,win=[],[],[]
    for g in args.suites:
        x,y,z=collect(g)
        stats.extend(x)
        lat.extend(y)
        win.extend(z)
        print(g,"verified",len(x),"trials,",len(z),"samples")
    args.out.mkdir(parents=True,exist_ok=True)
    dims=["suite","profile","engine"]
    def write(name,rows):
        if not rows:
            return
        with (args.out/(name+".csv")).open("w",encoding="utf8",newline="") as f:
            writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
            writer.writeheader()
            for record in rows:
                writer.writerow({k:round(v,6) if type(v) is float else v for k,v in record.items()})
    write("runs",stats)
    write("operations",lat)
    write("windows",win)
    write("run_medians",group_medians(stats,dims))
    write("operation_medians",group_medians(lat,dims+["operation"]))


if __name__=="__main__":
    main()
