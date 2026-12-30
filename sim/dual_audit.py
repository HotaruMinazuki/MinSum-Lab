"""Exhaustive and randomized checks for DUAL.md.

From MinSum-Lab: python -B -m sim.dual_audit --output sim/logs/dual_audit.json
"""
from __future__ import annotations

import argparse
import itertools
import json
import platform
import random
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from . import (Decay, KV, OnlineDual, cover_dp, declining_certificate, dual_rows,
               frames, greedy_rows, interval_optimum, opt_cost, verify_dual)
from .audit import require
from .declining import _global_row, _solve


def static(counts):
    for n in range(7):
        for xs in itertools.product([None, 0, 1, 4], repeat=n):
            mixed, greedy = tuple(dual_rows(xs)), tuple(greedy_rows(xs))
            obj = declining_certificate(xs, audit=False)
            c = verify_dual(xs, mixed)
            require(mixed == greedy == obj.y, xs, mixed, greedy, obj.y)
            require(c.feasible and c.value == opt_cost(xs) == obj.path.cost, xs, c, obj)
            counts["static_complete"] += 1
    for w in (0, 1, 2, F(1, 3), 3 ** 200):
        d = OnlineDual()
        for i in range(15):
            z = d.step(w)
            require(z.value == opt_cost([w] * (i + 1)), w, i)
            require(all(0 <= q <= 1 for q in z.y[:-1]), z)
            counts["uniform_prefixes"] += 1


def dynamic_one(xs, counts, check_suffix=False, exact=True):
    cert = declining_certificate(xs, audit=True)
    fs = tuple(frames(xs))
    rows = tuple(_global_row(f) for f in fs)
    y, tight, pieces = _solve(rows, roots=True)
    counts["pieces_checked"] += len(pieces)
    counts["dynamic_trajectories"] += 1
    counts["dynamic_prefixes"] += len(xs)
    births = [f.t for f in fs if f.batch]
    for t in range(1, len(xs) + 1):
        earlier = 0
        for l in (x for x in births if x <= t):
            r = tight[l, t]
            require(r >= earlier, "left monotonicity", xs, t, l, r, earlier)
            if t > l:
                require(r >= tight[l, t - 1], "time monotonicity", xs, t, l, r)
            earlier = r
            q = 0 if l == 1 else len(rows[l - 2])
            paid = sum(y[t - 1][q:len(rows[r - 1])])
            require(paid >= 1, "one read", xs, l, t, r, paid, cert)
            if r > l:
                for i in range(q, len(rows[r - 2])):
                    got = sum(y[k - 1][i] for k in range(r, t + 1))
                    require(got >= rows[t - 1][i], "active mass", xs, i, t, got, cert)
                    counts["live_mass_checks"] += 1
            counts["tight_roots_checked"] += 1
        if check_suffix:
            yp, rp, _ = _solve(rows[:t], roots=True)
            require(yp == y[:t], "causal payments", xs, t, yp, y)
            require(rp == {k: v for k, v in tight.items() if k[1] <= t},
                    "causal roots", xs, t, rp, tight)
            counts["root_prefix_consistency"] += 1
    if check_suffix:
        # Removing old versions from an LSM suffix must use the GLOBAL reduced
        # rows; this independently checks suffix invariance in that instance.
        for l in births:
            cut = 0 if l == 1 else len(rows[l - 2])
            tail = tuple(row[cut:] for row in rows)
            ys, rs, _ = _solve(tail, roots=True)
            require(ys == tuple(row[cut:] for row in y), "suffix", xs, l, y, ys)
            require(rs == {k: v for k, v in tight.items() if k[0] >= l},
                    "suffix roots", xs, l, tight, rs)
            counts["suffix_consistency"] += 1
    if exact:
        z = interval_optimum(xs).cost
        require(cert.value <= z <= cert.path.cost <= cert.value + cert.drops, xs, z, cert)
        counts["interval_comparisons"] += 1
        if z > cert.value:
            counts["lower_not_exact"] += 1
        if z < cert.path.cost:
            counts["rounding_not_optimal"] += 1
        if not rows or len(rows[-1]) <= 3:
            require(z == cover_dp(xs).cost, "independent unrestricted DP", xs, z)
            counts["all_cover_comparisons"] += 1


def dynamic(counts, repeats, seed):
    for n in (3, 4):
        alphabet = ((None, 0, 1, 4, KV("A", 8, 3, 1), KV("A", 1), KV.delete("A", 1),
                     Decay(5, ((2, 3), (3, 0)))) if n == 3 else
                    (None, 0, 1, Decay(3, ((3, 2), (4, 0))), Decay(5, ((4, 0),))))
        for xs in itertools.product(alphabet, repeat=n):
            dynamic_one(xs, counts, check_suffix=True)
            counts["dynamic_complete"] += 1
    rng = random.Random(seed)
    for j in range(repeats):
        n = rng.randint(2, 10)
        xs = []
        for t in range(1, n + 1):
            w = F(rng.randint(0, 50), rng.choice((1, 2, 3, 8)))
            drops = tuple((s, w * F(n - s, n)) for s in range(t + 1, n + 1) if rng.random() < .36)
            old = Decay(w, drops)
            kv = KV(rng.randrange(4), w, rng.randint(t, n + 1), w / 10)
            xs.append(rng.choice((old, old, kv, (old, kv), (kv, old), 0,
                                  None, None, KV.delete(rng.randrange(4), 1))))
        dynamic_one(tuple(xs), counts, check_suffix=j % 4 == 0, exact=n <= 6)
        counts["dynamic_random"] += 1


def disprovals():
    out = {}
    for name, xs in {
        "mixed_difference_violates_constraint": [Decay(1, ((4, 0),)), 1, 3, 4],
        "mixed_difference_negative": [Decay(4, ((4, 0),)), Decay(1, ((5, 0),)), 2,
                                       Decay(2, ((7, 0),)), 2, Decay(4, ((7, 0),)), 0],
    }.items():
        n = len(xs)
        f = [[interval_optimum([None] * i + xs[i:j]).cost if i < j else 0
              for j in range(n + 1)] for i in range(n + 1)]
        y = [[f[i][j + 1] - f[i + 1][j + 1] - f[i][j] + f[i + 1][j]
              for i in range(j + 1)] for j in range(n)]
        if n == 4:
            bad = verify_dual(xs, y)
            require(not bad.feasible and bad.offending_mask == 9 and bad.interval == (4, 4), xs, y, bad)
        else:
            require(y[6][1] == -1, xs, y)
        cert = declining_certificate(xs, audit=True)
        out[name] = dict(status="DISPROVED", input=str(xs), true_F=f, invalid_mixed_y=y,
                         valid_y=cert.y, lower=cert.value, rounded=cert.path.cost, loss=cert.drops)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--random", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=302911)
    opts = ap.parse_args()
    counts = Counter()
    static(counts)
    dynamic(counts, opts.random, opts.seed)
    result = dict(status="PROVED for finite inputs only", python=platform.python_version(),
                  seed=opts.seed, counts=dict(counts), disprovals=disprovals())
    text = json.dumps(result, indent=2, ensure_ascii=False, default=str)
    print(json.dumps(counts, indent=2))
    if opts.output:
        opts.output.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
