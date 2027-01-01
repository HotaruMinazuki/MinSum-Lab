"""Replay archived choices, prefix bills, control pairs, and paired comparisons."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
import json
from math import ceil
from pathlib import Path

from .advisor import replay
from .run import ADDED, ORIGINAL, VALIDATE, cases, holdout, total
from ..flow import intervals
from ..stable import simulate

HERE = Path(__file__).resolve().parent


def check_actions(row, case):
    name, sizes, k, trace = case
    mode = row["mode"]
    expected = "mor" if mode in ("stock", "control") else mode
    assert row["case"] == name and row["policy"] == expected
    assert tuple(row["sizes"]) == sizes and tuple(row["trace"]) == trace and k == row["cap"]
    assert len(row["picks"]) == len(trace) == len(row["elapsed_ns"])
    assert all(t > 0 for t in row["elapsed_ns"])
    assert len(row["bottom"]) == len(sizes) and all(n > 0 for n in row["bottom"])
    assert row["rejected"] == 0 and row["max_l1"] < k * 5240 + 2600
    assert min(row["wal"], row["flush"], row["build"], row["drain"]) > 0
    assert row["max_live"] >= row["max_l1"] and row["stall_us"] >= 0
    held = set()
    forced = 0
    cost = 0
    for x, v in zip(trace, row["picks"]):
        cost += 4 + (4 if x in held else 0)
        held.add(x)
        if len(held) > k:
            assert v in held
            cost += sizes[v]
            held.remove(v)
            forced += 1
        else:
            assert v == -1
    assert sorted(held) == row["terminal"]
    cost += sum(sizes[x] for x in held)
    assert row["eligible"] == (0 if mode in ("stock", "control", "rr") else forced)
    assert 0 <= row["changed"] <= row["eligible"]
    if mode in ADDED:
        victims, price, ratio, denied = replay(sizes, k, trace, mode)
        assert victims == row["picks"] and price == cost
        row["max_ratio"] = ratio
        row["denied"] = denied
    if mode in ("stock", "control"):
        price, plan = simulate(trace, [(4, 4, n) for n in sizes], k, "mor")
        assert cost == price and row["picks"] == [v[0] if v else -1 for v in plan[:-1]]
    row["payload"] = cost


def read(path, traces, modes, groups):
    expected = {(name, mode) for name in traces for mode in modes}
    with path.open(encoding="utf8") as f:
        for line in f:
            r = json.loads(line)
            name, mode = r["case"], r["mode"]
            expected.remove((name, mode))
            assert mode not in groups[name]
            check_actions(r, traces[name])
            groups[name][mode] = r
    assert not expected


def deltas(groups, mode):
    return [Q(total(g[mode]), total(g["stock"])) - 1 for g in groups.values()]


def delta(v):
    return f"{float(v) * 100:+.2f}%"


def paired(groups):
    base = sum(total(g["stock"]) for g in groups.values())
    print(
        "mode, less/tie/more, min/max/aggregate vs stock, summed bytes, compaction reads,",
        "pooled p99/p99.9 ms, largest settled-step live SST bytes, stall us",
    )
    for mode in VALIDATE:
        d = deltas(groups, mode)
        rows = [g[mode] for g in groups.values()]
        elapsed = sorted(t for row in rows for t in row["elapsed_ns"])
        written = sum(total(r) for r in rows)
        print(
            mode,
            sum(x < 0 for x in d),
            d.count(0),
            sum(x > 0 for x in d),
            delta(min(d)),
            delta(max(d)),
            delta(Q(written, base) - 1),
            written,
            sum(r["compaction_read"] for r in rows),
            *(round(elapsed[ceil(len(elapsed) * q) - 1] / 1e6, 3) for q in (0.99, 0.999)),
            max(r["max_live"] for r in rows),
            sum(r["stall_us"] for r in rows),
        )
        if mode in ADDED:
            print(
                "  max prefix payload ratio",
                max(r["max_ratio"] for r in rows),
                "vetoes",
                sum(r["denied"] for r in rows),
            )


def audit(directory, validation):
    traces = {t[0]: t for t in (holdout() if validation else cases())}
    groups = defaultdict(dict)
    if validation:
        read(directory / "holdout.jsonl", traces, VALIDATE, groups)
    else:
        read(directory / "original.jsonl", traces, ORIGINAL, groups)
        read(directory / "added.jsonl", traces, ADDED, groups)
    updates = batches = forced = 0
    price_drift = []
    for name, case in traces.items():
        _, sizes, k, trace = case
        group = groups[name]
        stock, ctrl = group["stock"], group["control"]
        assert stock["picks"] == ctrl["picks"] and total(stock) == total(ctrl)
        for field in ("wal", "build"):
            assert len({r[field] for r in group.values()}) == 1
        fees = [r["flush"] for r in group.values()]
        price_drift.append(max(fees) - min(fees))
        offline, _ = intervals([(i, 4, 4, sizes[i]) for i in trace], k)
        for r in group.values():
            assert r["payload"] >= offline
            batches += len(trace)
            forced += sum(i != -1 for i in r["picks"])
        updates += len(trace)
        print(name, *[total(group[m]) for m in VALIDATE], "payload OPT", offline)
    print(
        "cases",
        len(traces),
        "runs",
        len(traces) * len(VALIDATE),
        "unique batches",
        updates,
        "total batches",
        batches,
        "pressure picks",
        forced,
        "largest within-case flush spread",
        max(price_drift),
    )
    paired(groups)
    if validation:
        for label in ("uniform12", "weighted12", "moving12", "scan12", "periodic12"):
            sub = {n: g for n, g in groups.items() if n.startswith(label + "_")}
            print(
                label,
                *(
                    f"{m} {delta(min(deltas(sub, m)))} to {delta(max(deltas(sub, m)))}"
                    for m in ("clock", "guard", "adapt")
                ),
            )
    return groups


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    ap = ArgumentParser()
    ap.add_argument("directory", nargs="?", type=Path, default=HERE)
    args = ap.parse_args()
    for validation in (False, True):
        audit(args.directory, validation)
