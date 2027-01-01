"""Validate recorded actions, reference costs and byte counts in the controlled replay."""

import argparse
import json
from pathlib import Path
from .flow import offline
from .replay import POLICIES, WIDTH, instances
from .stable import simulate
from .native import key


def total(r):
    return r["flush"] + r["compaction"] + r["drain"]


def rows(path):
    runs = [json.loads(x) for x in path.read_text(encoding="utf-8").splitlines()]
    table = {(r["case"], r["policy"]): r for r in runs}
    assert len(table) == len(runs)
    assert len({r["library_sha256"] for r in runs}) == 1
    steps = 0
    for case, sizes, k, trace in instances():
        group = [table.pop((case, p)) for p in POLICIES]
        ref = group[0]
        costs = tuple((WIDTH, WIDTH, x) for x in sizes)
        opt, plan = offline([(i, *costs[i]) for i in trace], k)
        assert simulate(trace, costs, k, "opt")[0] == opt
        assert ref["picks"] == group[2]["picks"]
        assert total(ref) == total(group[2])
        for r in group:
            for field in ("build_stats", "flush", "wal", "logical_bytes", "final_l2_bytes"):
                assert ref[field] == r[field], (case, field, ref[field], r[field])
            assert r["logical_bytes"] == len(trace) * WIDTH * (len(key(0, 0)) + 1024)
            assert tuple(r["trace"]) == trace and tuple(r["sizes"]) == sizes and r["cap"] == k
            assert len(trace) == len(r["elapsed_ns"]) == len(r["picks"])
            assert all(x > 0 for x in r["elapsed_ns"])
            S = set()
            records = 0
            for i, victims in zip(trace, r["picks"]):
                records += WIDTH * (1 + int(i in S))
                S.add(i)
                assert len(victims) == max(0, len(S) - k)
                for v in victims:
                    S.remove(v)
                    records += sizes[v]
            assert sorted(S) == r["terminal"]
            records += sum(sizes[i] for i in S)
            assert records == r["payload_records"] >= r["payload_opt_records"] == opt
            assert r["drain"] == sum(r["final_l2_bytes"][i] for i in S)
            if r["policy"] in ("payload_opt", "stable"):
                policy = "opt" if r["policy"] == "payload_opt" else "stable"
                cost, hist = simulate(trace, costs, k, policy)
                assert cost == records
                assert list(map(list, hist)) == r["picks"] + [r["terminal"]]
            steps += len(trace)
        print(
            case,
            *map(total, group),
            f"{100 * (total(group[4]) / total(ref) - 1):+.2f}%",
            "payload",
            group[4]["payload_records"],
            opt,
        )
    assert not table
    print("runs", len(runs), "updates", steps)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "input", nargs="?", type=Path, default=Path(__file__).with_name("windows.jsonl")
    )
    rows(ap.parse_args().input)
