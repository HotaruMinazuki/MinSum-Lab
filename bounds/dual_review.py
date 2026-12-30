"""External checks of sim/declining.py, independent of its H / D recurrences.

Run from MinSum-Lab with python -B bounds/dual_review.py.
Each input is at most four steps in the exhaustive part.  An occurrence of
a subset is a column in a literal weighted covering problem on (record,time).
"""

from __future__ import annotations

import dataclasses
import functools
import itertools
import json
import pathlib
import random
import sys
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from sim.declining import declining_certificate
from sim.model import Decay, KV


@dataclasses.dataclass(frozen=True)
class Record:
    b: int
    w: tuple[int | Fraction, ...]
    key: int | None = None
    raw: tuple[int | Fraction, ...] = ()


def all_prices(xs, a, mask, lsm):
    if not lsm:
        return sum(r.w[a-r.b] for i, r in enumerate(xs) if mask >> i & 1)
    return sum({r.key: r.raw[a-r.b] for i, r in enumerate(xs) if mask >> i & 1}.values())


def columns_and_opt(xs, n, y, lsm):
    """Exact integral weighted set cover. No laminar-family restriction."""
    points = [(i, t) for t in range(n) for i, r in enumerate(xs) if r.b <= t]
    incident = [[] for _ in points]
    count = 0
    for a in range(n):
        for mask in range(1, 1 << sum(r.b <= a for r in xs)):
            build = all_prices(xs, a, mask, lsm)
            for b in range(a, n):
                occupied = [p for p, (i, t) in enumerate(points) if a <= t <= b and mask >> i & 1]
                col = sum(1 << p for p in occupied)
                cost = build + b - a + 1
                supply = sum(y[t][i] for i, t in (points[p] for p in occupied))
                assert supply <= cost, (xs, a, b, mask, supply, cost)
                for p in occupied:
                    incident[p].append((col, cost))
                count += 1

    @functools.cache
    def dp(missing):
        if missing == 0:
            return 0
        p = (missing & -missing).bit_length() - 1
        return min(c + dp(missing & ~col) for col, c in incident[p])

    val = dp((1 << len(points)) - 1)
    dp.cache_clear()
    return val, count


def greedy(xs, n):
    """Greedy point-by-point allocation under *all* active column inequalities.
    A drop converts the lost weight into an adjacent retired piece.  Greedily
    increment the newest active piece for the current endpoint.  This does not
    use prefix-minimum invariants nor the offline rounding algorithm.
    """
    pieces = []
    for i in reversed(range(len(xs))):
        r = xs[i]
        pieces.append((i, r.b, n, r.w[-1]))
        for t in reversed(range(r.b+1, n)):
            drop = r.w[t-1-r.b] - r.w[t-r.b]
            if drop:
                pieces.append((i, r.b, t, drop))
    paid = [[0] * len(pieces) for _ in range(n)]
    ans = [[0] * sum(r.b <= t for r in xs) for t in range(n)]
    for t in range(n):
        for j, (i, birth, death, size) in enumerate(pieces):
            if not birth <= t < death:
                continue
            limit = None
            for a in range(birth, t+1):
                # Tightest column containing j includes every *other* piece
                # with positive net dual surplus, whether active or retired.
                bound = size + t - a + 1 - sum(row[j] for row in paid[a:t+1])
                for k, (_, b, d, w) in enumerate(pieces):
                    if k != j and b <= a:
                        gain = sum(row[k] for row in paid[a:t+1]) - (w if a < d else 0)
                        bound -= max(0, gain)
                limit = bound if limit is None else min(limit, bound)
            assert limit >= 0
            paid[t][j] = limit
            ans[t][i] += limit
    return tuple(map(tuple, ans))


def check(input_batches, xs, lsm=False):
    n = len(input_batches)
    cert = declining_certificate(input_batches, audit=True)
    independent = greedy(xs, n)
    assert independent == cert.y, (input_batches, independent, cert.y)
    opt, count = columns_and_opt(xs, n, independent, lsm)
    first = sum(r.w[0] for r in xs)
    loss = first - sum(r.w[-1] for r in xs)
    assert first == cert.first_build and loss == cert.drops
    assert first <= cert.value <= opt <= cert.path.cost <= cert.value + loss
    return count, loss == 0, cert.value < opt, cert.path.cost > opt


def exhaust():
    n = 4
    options = [[None, *itertools.combinations_with_replacement((2, 1, 0), n-b)] for b in range(n)]
    for v in itertools.product(*options):
        xs = [Record(b, w) for b, w in enumerate(v) if w]
        batches = [None if w is None else Decay(w[0], tuple(enumerate(w[1:], b+2)))
                   for b, w in enumerate(v)]
        yield check(batches, xs)


def lsm_random(seed=26037, trials=480):
    rnd = random.Random(seed)
    for _ in range(trials):
        n = 4
        births = sorted(rnd.randrange(n) for _ in range(rnd.randrange(5)))
        keys = [rnd.randrange(2) for _ in births]
        batches = [[] for _ in range(n)]
        xs = []
        for j, (b, k) in enumerate(zip(births, keys)):
            w = Fraction(rnd.randrange(15), rnd.randrange(1, 5))
            z = w * Fraction(rnd.randrange(3), 2)
            expires = rnd.randrange(b, n + 2)
            deleted = rnd.randrange(6) == 0
            batches[b].append(KV.delete(k, w) if deleted else KV(k, w, expires+1, z))
            raw = tuple(w if deleted or t < expires else z for t in range(b, n))
            prices = tuple(0 if any(keys[h] == k and births[h] <= t for h in range(j+1, len(keys)))
                           else raw[t-b] for t in range(b, n))
            xs.append(Record(b, prices, k, raw))
        yield check(batches, xs, True)


def stats(cases):
    rows = list(cases)
    return {"traces": len(rows), "literal_columns": sum(r[0] for r in rows),
            "no_global_loss": sum(r[1] for r in rows),
            "strict_dual_gap": sum(r[2] for r in rows),
            "strict_witness_gap": sum(r[3] for r in rows)}


if __name__ == "__main__":
    print(json.dumps({"decreasing_4_steps": stats(exhaust()),
                      "lsm_4_steps_seed_26037": stats(lsm_random())}, indent=2))
