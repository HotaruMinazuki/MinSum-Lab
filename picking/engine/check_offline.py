"""Independent all-actions DP for the lower byte model and live oracle audit."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

from .check import read, delta
from .check_bytes import events
from .collect_bytes import panel, MODES as FIRST
from .collect_offline import lower_plan, MODES
from .meter import F, H, low, Filter
from .run import total

HERE = Path(__file__).resolve().parent


def by_masks(n, k, trace):
    # Each step pays the flush, the hit price if present, and the down price
    # on overflow. Add an explicit final drain. No interval or flow algorithm.
    prices = [low(size) for size in n]

    @lru_cache(None)
    def drop(mask):
        return [(mask ^ (1 << i), cost) for i, cost in enumerate(prices) if mask >> i & 1]

    states = {0: 0}
    tested = 0
    for x in trace:
        bit = 1 << x
        result = {}
        for mask, start in states.items():
            union = mask | bit
            bill = start + F[0] + (H[0] if mask & bit else 0)
            if union.bit_count() <= k:
                tested += 1
                if union not in result or bill < result[union]:
                    result[union] = bill
            else:
                for held, fee in drop(union):
                    tested += 1
                    paid = bill + fee
                    if held not in result or paid < result[held]:
                        result[held] = paid
        states = result
    return min(price + sum(c for _, c in drop(mask)) for mask, price in states.items()), tested


def audit(archive, first):
    cases = {job[0]: job for job in panel()}
    g = defaultdict(dict)
    h = defaultdict(dict)
    read(archive, cases, MODES, g)
    read(first, cases, FIRST, h)
    maxratio = Q(187, 186)
    bounds = defaultdict(Counter)
    steps = 0
    counts = Counter()
    ratios = defaultdict(list)
    files = []
    for name, rows in g.items():
        _, n, k, trace = cases[name]
        assert len(set(n)) == len(n) and k <= 5 and all(x in range(40, 256, 16) for x in n)
        opt, plan = lower_plan(n, k, trace)
        dp, tested = by_masks(n, k, trace)
        assert dp == opt
        steps += tested
        assert tuple(rows["oracle"]["picks"]) == plan
        assert len({r["wal"] for r in rows.values()}) == 1
        assert len({r["build"] for r in rows.values()}) == 1
        bills = {}
        counts["lower"] += opt
        for mode, r in rows.items():
            lo, hi, c, d = r["live_bounds"]
            assert H[0] <= lo <= hi <= F[1] and 1300 <= c <= d <= 1450
            files.append((lo, hi, c, d))
            bills[mode] = events(r, bounds)
            assert opt <= total(r)
            counts[mode] += total(r)
            ratios[mode].append(Q(total(r), opt))
            if mode == "oracle":
                assert total(r) <= maxratio * opt
                continue
            ref = h[name][mode]
            assert r["picks"] == ref["picks"] and r["terminal"] == ref["terminal"]
            assert total(r) == total(ref)
            for field in ("steps_flush", "steps_compact", "steps_drain", "wal", "build"):
                assert r[field] == ref[field]
        meter = Filter(n, k, "meter")
        for t, x in enumerate(trace):
            y, ref = meter.step(x)
            assert rows["meter"]["picks"][t] == y and rows["stock"]["picks"][t] == ref
            assert bills["meter"][t] <= meter.X and bills["stock"][t] >= meter.M
            assert meter.X * 100 <= 105 * meter.M
        for mode in FIRST:
            assert opt <= total(h[name][mode])
            ratios["initial " + mode].append(Q(total(h[name][mode]), opt))
            counts["initial " + mode] += total(h[name][mode])
    print("cases", len(g), "trials", len(g) * len(MODES), "DP actions", steps)
    print(
        "actual metadata",
        min(x[0] for x in files),
        max(x[1] for x in files),
        min(x[2] for x in files),
        max(x[3] for x in files),
    )
    print("bounds", {k: (min(v), max(v), sum(v.values())) for k, v in bounds.items()})
    print("total lower optimum", counts["lower"])
    for mode, data in ratios.items():
        print(
            mode,
            counts[mode],
            "excess over lower",
            delta(Q(counts[mode], counts["lower"]) - 1),
            delta(min(data) - 1),
            delta(max(data) - 1),
        )
    saved = counts["stock"] - counts["meter"]
    assert counts["stock"] > counts["oracle"] >= counts["lower"]
    print(
        "fraction of gap closed, conditional lower to observed oracle",
        delta(Q(saved, counts["stock"] - counts["lower"])),
        delta(Q(saved, counts["stock"] - counts["oracle"])),
    )
    return g


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires assertions")
    p = ArgumentParser()
    p.add_argument("directory", type=Path, nargs="?", default=HERE)
    root = p.parse_args().directory
    audit(root / "offline_panel.jsonl", root / "byte_panel.jsonl")
