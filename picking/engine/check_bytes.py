"""Verify each recorded step before aggregating any RocksDB byte results."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

from .check import delta, deltas, read
from .collect_bytes import MODES, TRAFFIC, panel
from .meter import DEN, NUM, F, H, Filter, high, low
from .run import total


def assumptions():
    bands = tuple(range(40, 256, 16))
    beta = max(
        Q(F[1], F[0]),
        Q(sum((F[1], H[1])), sum((F[0], H[0]))),
        max(Q(high(n), low(n)) for n in range(40, 257)),
    )
    assert beta == Q(187, 186)
    # These score bounds require an independent file-size assumption.
    # They are not used in place of checking the actual stock picks below.
    gap = min(1024 * low(n + 16) // F[1] - 1024 * high(n) // H[0] for n in bands[:-1])
    assert gap > 0
    for k in range(1, 6):
        assert F[1] * k < 5240 * k + 2600 < H[0] * (k + 1)
    print("endpoint beta", beta, "conditional score gap", gap)


def events(r, bounds):
    f, c, z = r["steps_flush"], r["steps_compact"], r["steps_drain"]
    assert len(c) == len(f) == len(r["trace"]) and len(z) == len(r["terminal"])
    assert sum(f) == r["flush"] and sum(c) == r["compaction"] and sum(z) == r["drain"]
    n = r["sizes"]
    present = set()
    paid = 0
    amounts = []
    for x, v, a, b in zip(r["trace"], r["picks"], f, c):
        assert F[0] <= a <= F[1], (r["case"], a)
        bounds["f"][a] += 1
        if x in present:
            assert v < 0 and H[0] <= b <= H[1]
            bounds["h"][b] += 1
        elif v < 0:
            assert b == 0
            bounds["initial"][b] += 1
        else:
            assert low(n[v]) <= b <= high(n[v])
            bounds["down"][b - 1048 * n[v]] += 1
        present.add(x)
        if v >= 0:
            present.remove(v)
        paid += a + b
        amounts.append(paid)
    assert sorted(present) == r["terminal"]
    for v, b in zip(r["terminal"], z):
        assert low(n[v]) <= b <= high(n[v])
        bounds["drain"][b - 1048 * n[v]] += 1
    assert paid + sum(z) == total(r)
    return amounts


def audit(path, jobs=panel, modes=MODES):
    assumptions()
    traces = {job[0]: job for job in jobs()}
    groups = defaultdict(dict)
    read(path, traces, modes, groups)
    bounds = defaultdict(Counter)
    prefixes = Counter()
    ceiling = defaultdict(list)
    for name, g in groups.items():
        stock = g["stock"]
        assert stock["picks"] == g["control"]["picks"]
        assert total(stock) == total(g["control"])
        assert len({r["wal"] for r in g.values()}) == 1
        assert len({r["build"] for r in g.values()}) == 1
        pay = {key: events(r, bounds) for key, r in g.items()}
        for mode in modes:
            row = g[mode]
            ratios = [Q(x, y) for x, y in zip(pay[mode], pay["stock"])]
            row["paid_ratio"] = max(ratios)
            if mode not in NUM:
                continue
            model = Filter(row["sizes"], row["cap"], mode)
            limit = Q(NUM[mode], DEN)
            for t, x in enumerate(row["trace"]):
                drop, orig = model.step(x)
                assert row["picks"][t] == drop and stock["picks"][t] == orig
                assert pay[mode][t] <= model.X and pay["stock"][t] >= model.M
                assert ratios[t] <= Q(model.X, model.M) <= limit
                settled_x = model.X + sum(high(model.n[j]) for j in model.S)
                settled_m = model.M + sum(low(model.n[j]) for j in model.adviser.states[0])
                assert Q(settled_x, settled_m) <= limit
                prefixes["tested"] += 1
                prefixes["different state"] += model.S != model.adviser.states[0]
            assert total(row) <= settled_x and total(stock) >= settled_m
            assert Q(total(row), total(stock)) <= limit
            row["vetoes"] = model.vetoes
            row["admitted"] = model.changes
            row["attempts"] = model.attempts
            ceiling[mode].append(model.min_slack)
    assert all(min(slacks) >= 0 for slacks in ceiling.values())
    print(
        "cases",
        len(groups),
        "rows",
        len(groups) * len(modes),
        "picks",
        sum(
            v["eligible"] if m not in ("control", "stock") else sum(i >= 0 for i in v["picks"])
            for g in groups.values()
            for m, v in g.items()
        ),
        dict(prefixes),
    )
    print(
        "ranges and counts", {k: (min(v), max(v), sum(v.values())) for k, v in bounds.items()}
    )
    base = sum(total(g["stock"]) for g in groups.values())
    print(
        "mode better same worse min max aggregate paid_max written read p99 p999 live L1 stall vetoes changes"
    )
    for m in modes:
        rows = [g[m] for g in groups.values()]
        d = deltas(groups, m)
        elapsed = sorted(t for r in rows for t in r["elapsed_ns"])
        written = sum(total(r) for r in rows)
        p = [round(elapsed[ceil(Q(p, 1000) * len(elapsed)) - 1] / 1e6, 3) for p in (990, 999)]
        print(
            m,
            sum(x < 0 for x in d),
            d.count(0),
            sum(x > 0 for x in d),
            delta(min(d)),
            delta(max(d)),
            delta(Q(written, base) - 1),
            delta(max(r["paid_ratio"] for r in rows) - 1),
            written,
            sum(r["compaction_read"] for r in rows),
            *p,
            max(r["max_live"] for r in rows),
            max(r["max_l1"] for r in rows),
            sum(r["stall_us"] for r in rows),
            sum(r.get("vetoes", 0) for r in rows),
            sum(r["changed"] for r in rows),
        )
    for family in TRAFFIC:
        sub = {s: g for s, g in groups.items() if s.startswith(family + "_")}
        if not sub:
            continue
        print(
            family,
            *(
                f"{m} {delta(min(deltas(sub, m)))} to {delta(max(deltas(sub, m)))}"
                for m in modes[2:]
            ),
        )
    return groups


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    ap = ArgumentParser()
    ap.add_argument(
        "archive", type=Path, nargs="?", default=Path(__file__).with_name("byte_panel.jsonl")
    )
    audit(ap.parse_args().archive)
