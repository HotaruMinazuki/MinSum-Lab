"""Verify the archived benchmark numbers and optionally check historical Git blobs.

Python >=3.11. Run from a full clone to use --history. Does not run a database.
"""
import argparse
import csv
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from statistics import median
import sys
from tempfile import TemporaryDirectory

from aggregate import AGREE, BASE, load

GROUPS = {
    "tables": "uniform_study uniform_ooc uniform_steady tuned_study tuned_ooc tuned_sustained meter_ablation probe_unit_512 probe_unit_2048 probe_unit_8192 probe_unit_32768",
    "direct": "direct_index direct_heads",
    "churn": "churn_heads",
    "native": "native_study native_heads native_index native_ooc native_sustained"
}
COMMITS = {
    "uniform": "e77b6d4343ff20821ed4d13181985ba1d0c9f85d",
    "tuned": "d4e0a6e52bf693d9b79bf216181812180f66cf6d",
    "direct": "5832c60af1b69457e788ebed2a69a3191c3824d3",
    "churn": "f25b4bb613e6a00d92163dc1b48995f95fb702d7",
    "drain": "7ad119cd88ed12d4b6498b58471a71e800ed2077",
    "native": "0184f9b7549e7e244cc4f49f8a9a216ae93f39a7",
}


@lru_cache(None)
def blob(version, filename):
    path = filename.replace("\\", "/")
    data = subprocess.check_output(["git", "cat-file", "blob", COMMITS[version]+":"+path],
                                   cwd=BASE.parent)
    return sha256(data).hexdigest()


def compare(path, expected):
    if path.read_bytes() != expected.read_bytes():
        raise AssertionError(f"table disagreement in {path}")


def suite(name, history):
    folder = BASE/"logs"/name
    m = load(folder/"manifest.json")
    version = name.split("_")[0]
    if version in ("meter", "probe"):
        version = "tuned"
    if history:
        files = dict(m["source"])
        files["evaluation/replay.py"] = m["python_adapter_sha256"]
        # The first cohort predates the runner field.
        if "runner_sha256" in m:
            files["evaluation/run_suite.py"] = m["runner_sha256"]
        for path, expected in files.items():
            actual = blob(version, path)
            if actual != expected:
                raise AssertionError((version, name, path, actual, expected))
    n = 0
    for profile, *_ in m["plan"]:
        oracle = load(folder/(profile+".oracle.json"))
        for rep in range(m["repeats"]):
            for engine in m["engines"]:
                p = folder/f"{profile}.{rep}.{engine}.match.json"
                claim = load(p)
                if not claim["matched"] or any(claim[k] != oracle[k] for k in AGREE):
                    raise AssertionError(f"mismatch in {p}")
                n += 1
    return n


def drain(history):
    raw = BASE/"logs"/"churn_drain"
    m = load(raw/"manifest.json")
    old = BASE/"logs"/m["source"]
    if sha256((old/"manifest.json").read_bytes()).hexdigest()!=m["original_manifest_sha256"]:
        raise AssertionError("churn manifest changed")
    if history:
        assert blob("drain","bench/settle.go")==m["go_sha256"]
        assert blob("drain","evaluation/settle.py")==m["script_sha256"]
    src = load(old/"manifest.json")
    oracle = load(old/(m["profile"]+".oracle.json"))
    rows = list(csv.DictReader((BASE/"churn_drain"/"runs.csv").open(encoding="utf8")))
    assert len(rows)==src["repeats"]*len(src["engines"])
    values = set()
    seen = set()
    for row in rows:
        tag = f'{m["profile"]}.{row["trial"]}.{row["engine"]}'
        assert tag not in seen
        seen.add(tag)
        rep = load(raw/(tag+".json"))
        run = load(old/(tag+".json"))
        eng = run["engine_metrics"]
        assert rep["after"]["runs"] <= 1
        for state in ("before","after"):
            r = rep[state]
            assert r["state_sha256"] == oracle["state_sha256"]
            assert sum(r["get_ns"]["hist"]) == r["get_ns"]["count"] == next(p[1] for p in src["plan"] if p[0]==m["profile"])
            assert r["state_keys"] == oracle["state_keys"]
            values.add(r["gets_sha256"])
        writes = sum(eng[k] for k in ("WALBytes","FlushBytes","MergeBytes"))
        tail = rep["drain_flush_bytes"]+rep["drain_merge_bytes"]
        assert int(row["before_writes"])==writes and int(row["tail_writes"])==tail
        assert float(row["after_amplification"])==(writes+tail)/run["write_bytes"]
        a, b = rep["before"], rep["after"]
        assert not (eng["Merging"] or eng["BackgroundError"] or eng["CleanupError"])
        assert rep["hard_working_set_bytes"] == src["working_set_mib"] << 20
        assert a["runs"] == eng["Runs"] and a["live_run_bytes"] == eng["LiveRunBytes"]
        assert a["wal_bytes"] == eng["WALSize"] and b["runs"] == 1 and not b["wal_bytes"]
        checks = dict(run_count=a["runs"],live_bytes=a["live_run_bytes"],
            before_merge_bytes=eng["MergeBytes"],after_merge_bytes=eng["MergeBytes"]+rep["drain_merge_bytes"],
            before_writes=writes,tail_writes=tail,after_writes=writes+tail,
            after_merge_read=eng["MergeReadBytes"]+rep["drain_merge_input"],
            after_amplification=(writes+tail)/run["write_bytes"],
            drain_ms=rep["drain_ns"]/1e6,drain_process_write_bytes=rep["drain_process_write_bytes"],
            after_run_bytes=b["live_run_bytes"],peak_rss_bytes=rep["peak_rss_bytes"])
        for key, v in (("pre",a),("post",b)):
            n = v["get_ns"]["count"]
            checks[key+"_get_s"] = n*1e9/v["get_ns"]["sum"]
            checks[key+"_probes"] = v["probes"]/n
            checks[key+"_scan_digest_ms"] = v["scan_with_digest_ns"]/1e6
            for p in ("p50","p95","p99","p999"):
                checks[key+"_get_"+p+"_us"] = v["get_ns"][p]/1000
        assert set(row) == set(checks) | {"trial","engine"}
        assert all(row[k]==str(value) for k,value in checks.items()), tag
    assert len(values)==1
    assert seen == {f'{m["profile"]}.{i}.{e}' for i in range(src["repeats"]) for e in src["engines"]}
    with (BASE/"churn_drain"/"medians.csv").open(encoding="utf8") as f:
        medians = list(csv.DictReader(f))
    assert [r["engine"] for r in medians] == src["engines"]
    for entry in medians:
        group = [row for row in rows if row["engine"] == entry["engine"]]
        assert int(entry["trials"]) == len(group)
        assert set(entry) == set(checks) | {"trials","engine"}
        for k in checks:
            assert float(entry[k]) == median(float(row[k]) for row in group), k
    print("drain", len(rows), "matching trials and two matching tables")
    return len(rows)


def main():
    if not __debug__:
        raise SystemExit("Use an ordinary Python interpreter without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history",action="store_true",help="compare archived SHA256 values to Git blobs")
    args = parser.parse_args()
    total = 0
    with TemporaryDirectory() as temp:
        for tab, group in GROUPS.items():
            names = group.split()
            trials = sum(suite(s,args.history) for s in names)
            directory = Path(temp)/tab
            subprocess.run([sys.executable, "-B", str(BASE/"aggregate.py"), *names, "--out", str(directory)],
                           cwd=BASE.parent, check=True, stdout=subprocess.DEVNULL)
            for name in ("runs","windows","operations","run_medians","operation_medians"):
                compare(directory/(name+".csv"), BASE/tab/(name+".csv"))
            assert trials == len(list(csv.DictReader((directory/"runs.csv").open(encoding="utf8"))))
            print(tab, trials, "matching trials and five matching tables")
            total += trials
    d = drain(args.history)
    print("verified",total,"engine trials and",d,"drain trials")
    if args.history:
        print("verified",blob.cache_info().currsize,"historical source files across six commits")


if __name__=="__main__":
    main()
