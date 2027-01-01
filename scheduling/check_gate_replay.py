"""Finite policy replay at the rational lower endpoint for gate_lower.md.

The algebraic root and all-input guarantee require the proof in the manuscript.
These tests deliberately use a nearby rational policy and check the resulting
finite inequalities directly in integer units, with exact arbitrary covers.
"""

from collections import Counter
from fractions import Fraction as Q
from math import ceil
from random import Random

from sim import KV, interval_optimum, score, verify_kv_reads


def play(L, n, rng, hist):
    x = Q(792511658875336, 10**15)
    r = 1 + x
    q = 2 * x - 1
    P = 2 * (1 - x) * L
    V = (x * x + x - 1) * L / (r + 1 / (3 * x)) - P
    a = rng.randint(1, L // 8)
    b = rng.randint(a, 3 * L // 8)
    trace = [KV(0, L)]
    path = [(1,)]
    active, last = {}, {}
    g, serial, X, universe = 0, 1, 1, 1
    special = False
    for i in range(1, n + 1):
        survivors = active
        if i >= 3:
            bag = active if i == 3 else last
            survivors = {k: v for k, v in bag.items() if rng.randrange(2)}
            if not survivors:
                survivors = bag.copy()
        y = sum(v[0] for v in survivors.values())
        w = a if i == 1 else b if i == 2 else rng.randint(1, L - y)
        amounts = [w]
        if w > 1 and i > 1 and rng.randrange(4):
            u = rng.randrange(1, w)
            amounts = [u, w - u]
        batch = []
        last = {}
        for z in amounts:
            bit = universe + 1
            universe |= bit
            batch.append(KV(serial, z))
            last[serial] = (z, bit)
            serial += 1
        for k in active:
            if k not in survivors:
                batch.append(KV.delete(k, 0))
                universe = 2 * universe + 1
        active = {**survivors, **last}
        assert (i == 1) == (y == 0)
        H = g + P + (1 - x) * w - x * y
        T = L - w - y - H
        F = g + y - x * w
        if i == 1:
            op = 2
        elif i == 2:
            op = 3 if max(F - V + w - q * T - r * y, F - V + w - 3 * x * T) <= 0 else 2
        elif H <= 0:
            op = 1
        elif F <= V:
            op = 2
        else:
            op = 3
        hist["op" + str(op)] += 1
        limit = {1: L, 2: 1, 3: ceil(T)}[op]
        if op == 3:
            assert 1 <= limit <= L - y - w
            v = max(0, y - b)
            p = min(y, T + v, 2 * T) if i == 3 and special else min(y, T)
            g = F + w - q * T - r * p
            assert g <= V
            hist["first_frame"] += int(limit == 1)
            hist["special_delay"] += int(i == 3 and special)
        if op == 2:
            assert F <= 0
            g = F
        if i == 2:
            special = op == 2
        more = op != 1 and i < n
        stop = limit if more else rng.choice((L, limit, rng.randint(1, L)))
        if not more:
            hist["before_merge"] += int(stop < limit)
            hist["at_reset"] += int(stop == L)
        local = universe ^ X
        prior = path[-1][-1]
        new = local ^ sum(bit for _, bit in survivors.values())
        for day in range(1, stop + 1):
            trace.append(batch if day == 1 else None)
            if day == L:
                out = (universe,)
            elif day >= limit:
                out = (X, local)
            else:
                out = (X, prior, new)
            path.append(out)
        if not more:
            break
    actual = score(trace, path)
    opt = interval_optimum(trace)
    assert opt.cost <= actual.cost <= r * opt.cost, (L, trace, path, actual.cost, opt.cost)
    hist["traces"] += 1
    hist["frames"] += len(trace)
    hist["reads"] += verify_kv_reads(trace, path)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = Random(392560)
    hist = Counter()
    for case in range(1000):
        play(rng.choice((10, 13, 16, 24, 32, 49, 64, 80)), rng.randint(3, 6), rng, hist)
    print(dict(hist))
