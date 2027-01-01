"""Exact arithmetic and integer-input tests for the scheduler in cushion.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from random import Random

from check_measured_relay import round_sample
from check_paired import as_batches, score, cover_dp
from cushion import SIGMA, MeasuredCushion, MeasuredCushionLSM
from root3 import ROOT
from sim import KV, frames, verify_kv_reads


def field():
    # Compare against an independent enclosing interval of width 10^-90.
    scale = 10**90
    lo = Q(isqrt(3 * scale**2), scale)
    hi = lo + Q(1, scale)
    assert lo < ROOT < hi and ROOT * ROOT == 3
    rng = Random(71623)
    for _ in range(2000):
        a, b, c, d = (Q(rng.randrange(-300, 300), rng.randrange(1, 400)) for _ in range(4))
        x, y = a + b * ROOT, c + d * ROOT
        low, high = sorted(((a - c) + (b - d) * u for u in (lo, hi)))
        if low == high == 0:
            assert x == y
        else:
            assert high < 0 or low > 0
            assert (x < y) == (high < 0)
            assert (x > y) == (low > 0)
        assert x * y == (a * c + 3 * b * d) + (a * d + b * c) * ROOT
        if y:
            assert (x / y) * y == x


def audit():
    counts = Counter()

    def run(rows, parity, short=True):
        xs = as_batches(rows, False)
        a = MeasuredCushion()
        path = []
        delta = Q(0)
        for t, row in enumerate(rows):
            path.append(
                a.next_quotes(len(row), lambda i, D: round_sample(row[i], i, D, t, parity))
            )
            p = a.policy
            assert all(y > 0 and y >= x for x, y in zip(row, p.weights))
            delta += sum(p.weights) - sum(row)
            assert 0 <= delta < Q(1, 4)
            if row:
                assert p.cost + 1 <= 3 * p.H + p.loss
                assert p.cost + 1 <= (3 + SIGMA) * (p.B0 + p.S)
                assert p.G == 0
            counts["frames"] += 1
        true = score(xs, path).cost
        assert true <= a.policy.cost
        counts["samples"] += a.quotes
        counts["traces"] += 1
        if short:
            opt = cover_dp(xs).cost
            assert a.policy.B0 + a.policy.S <= opt + delta
            assert true <= (3 + SIGMA) * opt
            counts["exact"] += 1

    run([(), (0,), (0, 0)], 0)
    run([(), (), ()], 1)
    for u, v, z in product((Q(1, 3), Q(17, 7), 9), (Q(3, 5), Q(13, 3), 8), (0, 1)):
        run([(u,), (u, v), (Q(u) / 2, v, Q(5, 7)), (Q(u) / 3, Q(v) / 2, Q(2, 7))], z)
    for y in (Q(5, 2), 2):
        for z in range(2):
            run([(5,), (5, 6), (5, 6, 10)] + [(5, y, 10)] * 5, z)
    rng = Random(11803)
    for j in range(35):
        row = []
        rows = []
        for _ in range(14):
            if not row or rng.randrange(4):
                row.append(Q(rng.randrange(4, 75), 5))
            if rng.randrange(2):
                i = rng.randrange(len(row))
                row[i] = max(Q(1, 3), row[i] / 2)
            rows.append(tuple(row))
        run(rows, j % 2, False)

    for seq in product(
        (None, KV("x", 5, expires=3, tombstone=1), KV("x", 3), KV.delete("x", 0), KV("y", 4)),
        repeat=3,
    ):
        xs = seq + (None,)
        out = []
        b = MeasuredCushionLSM()
        for t, f in enumerate(frames(xs)):
            out.append(b.next_frame(f, lambda i, D: round_sample(f.sizes[i], i, D, t, 0)))
        result = score(xs, out)
        assert result.cost <= b.virtual.policy.cost
        assert result.cost <= (3 + SIGMA) * cover_dp(xs).cost
        counts["lsm_exact"] += 1
        counts["reads"] += verify_kv_reads(xs, out)
    return dict(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    field()
    print(audit())
