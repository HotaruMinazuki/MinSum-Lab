"""Adversarial rounding for General Min-Sum with interval observations."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from random import Random

from .absorb import EPS, FLOOR, KAPPA, L, coefficients
from .check_absorb import Model
from .check_boundary import compare
from .interval_tags import screen
from .measured import MeasuredIntervals, SCALE
from sim.model import union, members
from sim.oracle12_audit import check_rows, deals
from sim.setopt import evaluate, set_dp


def audit():
    rng, counts = Random(986655), Counter()
    # Force genuinely nonmonotone replies in a single geometric group.
    for n in range(2, 10):
        loads = [KAPPA+Q(n-i, 10**7) for i in range(n)]
        for noise in product((0, 1), repeat=n):
            prices = [1+v*FLOOR for v in noise]
            hit = screen(loads, prices.__getitem__, KAPPA, EPS, Q(0))
            if hit:
                index, price = hit
                assert price == prices[index] and KAPPA*price < loads[index]
            else:
                index = n
            assert all(x <= KAPPA*(1+EPS)*(1+FLOOR) for x in loads[:index])
            counts['group_patterns'] += 1
    for z in range(240):
        rows = deals(rng, rng.randrange(1, 8), rng.randrange(2, 14), z % 3)
        check_rows(rows)
        padded = [(Q(0),)+tuple(x+FLOOR for x in r[1:]) for r in rows]
        a = MeasuredIntervals(audit=True)
        out, pieces, offsets = [], [], [0]
        for t, row in enumerate(rows):
            n = len(row).bit_length()-1
            fresh = n > offsets[-1]
            if fresh:
                pieces.append((1 << n)-(1 << offsets[-1]))
                offsets.append(n)

            def sample(i, j):
                assert fresh and 0 <= i < j < len(offsets)
                x = row[(1 << offsets[j])-(1 << offsets[i])]*SCALE
                counts['queries'] += 1
                return floor(x+1) if (i+t+z) % 2 else ceil(x-1)

            files = a.advance(fresh, sample)
            out.append(tuple(union(pieces[x.bit_length()-1] for x in members(f)) for f in files))
            if fresh:
                for i in range(len(pieces)-1):
                    end = len(pieces)-1
                    suffix = (1 << end)-(1 << i)
                    price = padded[t][(1 << offsets[end])-(1 << offsets[i])]
                    mass = sum(x for m, x in a.snapshots[-1].items() if not m & ~suffix)
                    assert mass <= max(a.budgets[-1], KAPPA*(1+EPS)*price)
                    counts['suffixes'] += 1
            counts['frames'] += 1
        result = evaluate(rows, out)
        assert result.build <= a.paid and result.cost <= a.cost_upper
        paths = [[(len(r)-1,) if len(r)>1 else () for r in rows]]
        if len(rows[-1]) <= 8:
            paths.append(set_dp(rows).covers)
            counts['arbitrary_cover_dp'] += 1
        cb, cr = coefficients(EPS)
        for path in paths:
            compare(a, padded, path, result, counts, pieces, model=Model)
            raw, proxy = evaluate(rows, path), evaluate(padded, path)
            assert result.cost <= cb*proxy.build+L*proxy.read <= cb*raw.build+cr*raw.read
    return dict(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(audit())
