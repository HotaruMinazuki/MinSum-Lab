"""Exact checks of the extra-slot savings and physical schedules. No floats."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
from random import Random

from . import compact_cost, cover_dp
from .spare_slot import near_tight, plans


def at_most_L(a, b):
    # a <= (35-sqrt(5))*b/20, with b nonnegative
    v = 35*b-20*a
    return b >= 0 and v >= 0 and v*v >= 5*b*b


def replay(ws, masks, d, stats):
    """Discard only subsumed files. A split, omitted batch or overflow fails."""
    @lru_cache(None)
    def weight(mask):
        return sum(w for j, w in enumerate(ws) if mask >> j & 1)
    assert len(masks) == len(ws)
    active = []
    charge = 0
    for i, mask in enumerate(masks):
        assert 1 << i <= mask < 1 << (i+1)
        assert all(not (x & mask) or (x & mask) == x for x in active)
        active = [x for x in active if not (x & mask)]+[mask]
        assert len(active) <= d and sum(active) == (1 << (i+1))-1
        charge += weight(mask)-ws[i]
        stats["frames"] += 1
        stats["nonsuffix"] += int(mask+(mask & -mask) != 1 << (i+1))
    stats["plans"] += 1
    return charge


def two_slot_gain(ws):
    """Interval packing DP, independent of the minimum-cost tree routine."""
    s, prefix = [0], [0]
    for w in ws:
        prefix.append(prefix[-1]+w)
    for t in range(1, len(ws)+1):
        s.append(max([s[-1]]+[s[j-1]+(t-j)*prefix[j] for j in range(1, t)]))
    return s[-1]


def optimum(ws, d):
    return compact_cost(ws, [1]*len(ws), d, fast=False)-sum(ws)


def audit():
    rng = Random(252717)
    stats = Counter()

    def trial(ws, d, brute=False, extra=False):
        cost = optimum(ws, d)
        gap = cost-optimum(ws, d+1)
        tri = d*(d+1)//2
        assert at_most_L(cost-(tri-1)*gap, gap)
        assert at_most_L(cost-(d-1)*gap-sum(min(j*gap, sum(ws)) for j in range(1, d)), gap)
        if brute:
            for slots in (d, d+1):
                assert cover_dp(ws, slots).cost-sum(ws) == optimum(ws, slots)
                stats["overlap_dp"] += 1
        if d == 1:
            assert two_slot_gain(ws) == gap
            stats["two_slot"] += 1

        def check(quotas):
            data = plans(ws, d, quotas)
            assert replay(ws, data.original, d, stats) == cost
            gains = [cost-replay(ws, p, d+1, stats) for p in data.alternatives]
            top_gain = cost-replay(ws, data.top_only, d+1, stats)
            assert at_most_L(data.top_rewrites, top_gain)
            assert data.top_rewrites+sum(data.ranked.values()) == cost
            assert 0 <= top_gain <= gap and all(0 <= g <= gap for g in gains)
            selected = sum(x for (h, i), x in data.ranked.items() if i <= quotas[h-1])
            assert sum(gains) == selected+top_gain
            assert sum(gains) <= (1+sum(quotas))*gap
            assert top_gain+sum(max(0, x-gap) for x in data.ranked.values()) <= gap
            for h in range(1, d):
                assert sum(x for (k, j), x in data.ranked.items()
                           if k == h and j >= 2) <= sum(ws)
            return data
        ref = check(tuple(range(d, 1, -1)))
        if extra:
            check(tuple(sum(ref.ranked.get((h, i), 0) > gap
                            for i in range(1, d-h+2)) for h in range(1, d)))
            check(tuple(rng.randrange(d-h+2) for h in range(1, d)))
        stats["inputs"] += 1
        return cost, gap

    for n in range(1, 7):
        for ws in product((0, 1, 9), repeat=n):
            for d in range(1, min(4, n)+1):
                trial(ws, d, brute=n <= 3)
    for d in range(1, 8):
        for _ in range(32):
            trial(tuple(rng.choice((0, 1, 2, 4, 7, 37, 10000))
                        for _ in range(rng.randrange(d+2, d+17))), d, extra=True)
    samples = []
    for d in range(1, 8):
        for n in (6, 14, 28, 42):
            cost, gap = trial(near_tight(d, n), d, extra=True)
            excess = F(cost, gap)-(d*(d+1)//2-1)
            if n == 42:
                assert F("1.63819659") < excess < F("1.63819661")
                samples.append(dict(d=d, tail=n, rewrites=cost, gain=gap,
                                    ratio=str(F(cost, gap))))
    assert trial((1,)*14, 4) == (10, 1)
    assert trial((1,)*13+(0,), 4) == (10, 1)
    assert stats["nonsuffix"]
    return dict(counts=dict(stats), near_tight=samples)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("logs")/"spare_slot.json"
    if parser.parse_args().save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
