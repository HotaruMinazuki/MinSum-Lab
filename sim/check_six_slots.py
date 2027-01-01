"""Independently integrate the controller and check both rational certificates."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import floor
from pathlib import Path
from random import Random

from . import compact_cost, cover_dp, run
from .check_four_slots import suffix_ledger
from .curve_inequalities import recheck as curves
from .six_inequalities import recheck as losses
from .six_slots import SixSlots, cap, parameters
from .three_slots import Refined, ThreeSlots


def audit():
    lv = parameters()
    assert parameters(9)[6].cost < F("2.775654")
    assert lv[6].bound == lv[6].cost < F("2.775654")

    stats = audit_layers(lv, cap, SixSlots)
    return dict(counts=stats, bound=str(lv[6].cost), curves=curves(), losses=losses())


def audit_layers(lv, cap, policy):
    top = len(lv)-1
    stats, rng = Counter(), Random(621541)

    @lru_cache(None)
    def visit(ws, k):
        n = len(ws)
        if not any(ws):
            return F(0), (F(0),)*n
        if ws[0] == 0:
            cost, growth = visit(ws[1:], k)
            return cost, (F(0),)+growth
        opt = compact_cost(ws, [1]*n, k)
        if k == 1:
            return opt, (F(0),)*n
        prog = Refined(k, lv)
        delta, assigned = [F(0)]*n, [F(0)]*n

        def record(a, t, g, y, inc, K):
            credit = K*inc/(prog.c*(prog.beta+y+inc))
            assert 0 <= credit <= g
            assert K*inc+prog.c*g*max(0, 1-y-inc) == lv[k].cost*credit
            for s in range(a, t+1):
                assigned[s] += credit
            delta[t] += inc
            stats["positive_pairs"] += int(credit > 0)

        z = [prog.feed(w, record) for w in ws]
        W, total = prog.table.mass, prog.total
        cuts = sorted({F(0), F(1)} | {(-x) % 1 for x in total})
        child, upper, hit = [F(0)]*n, [F(0)]*n, [F(0)]*n
        cost = W[-1]
        for left, right in zip(cuts, cuts[1:]):
            shift, prob, start = (left+right)/2, right-left, 1
            stats["shift_intervals"] += 1
            for t in range(1, n+1):
                merge = t == n or floor(total[t+1]+shift) > floor(total[t]+shift)
                if not merge:
                    if k >= 3:
                        upper[t] += prob*cap(k-1, lv[k-1].birth, W[t]-W[start], ws[t])
                    continue
                if t < n:
                    hit[t] += prob
                    cost += prob*W[t]
                if start < t:
                    sub, fees = visit(ws[start:t], k-1)
                    cost += prob*(sub-W[t]+W[start])
                    for i, x in enumerate(fees, start):
                        child[i] += prob*x
                start = t+1
        growth = []
        for t, w in enumerate(ws):
            assert assigned[t] <= W[t] and delta[t] <= hit[t] == z[t] <= 1
            direct = W[t]*(z[t]-delta[t])
            limit = cap(k, lv[k].birth, W[t], w)
            assert child[t] <= upper[t]
            assert direct+upper[t] <= limit
            if k >= 3 and t:
                assert z[t] == 1 or direct+upper[t] == limit
                assert z[t]*(W[t]+w) >= lv[k].growth*w
                stats["curve_steps"] += 1
                stats["strict_curves"] += int(limit < min(W[t], lv[k].birth*w))
                stats["history_terms"] += int(upper[t] > 0)
            growth.append(direct+child[t])
        assert opt <= cost <= W[-1]+lv[k].cost*(opt-W[-1])+sum(growth)
        assert cost <= lv[k].bound*opt
        return cost, tuple(growth)

    def trial(values, k=top, brute=False):
        ws = tuple(map(F, values))
        visit(ws, k)
        if brute:
            assert cover_dp(ws, k).cost == compact_cost(ws, [1]*len(ws), k)
            stats["overlap_dp"] += 1
        if any(ws):
            start = next(i for i, w in enumerate(ws) if w)
            suffix_ledger(ws[start:], lv, stats, k=k)
        assert run(ws, ThreeSlots(rng, _k=k, _lv=lv)).max_components <= k
        stats["inputs"] += 1

    for n in range(1, 7):
        for values in product((0, 1, 37), repeat=n):
            trial(values, brute=n <= 3)
    for k in range(3, top+1):
        for _ in range(36):
            trial([rng.choice((0, 1, 1, 4, F(1, 83), 100, 10000))
                   for _ in range(rng.randrange(k+2, k+8))], k)
        for v in (8, 113, 10000):
            trial([v**4, v**2, v, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0], k)
            trial([v**3, v**2, v**2, v**2, v, v, 1, 1, 1, 1, 0, 0, 0], k)
    for _ in range(24):
        ws = [None, (0, 0), (3, 9), (1, 0, 8), 1, None, 0, 1, 0, 0, 0, 100, 8]
        assert run(ws, policy(rng)).max_components <= top
        stats["mixed_batches"] += 1
    assert stats["strict_curves"] and stats["positive_tail_terms"] and stats["history_terms"]
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("logs")/"six_slots.json"
    if parser.parse_args().save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
