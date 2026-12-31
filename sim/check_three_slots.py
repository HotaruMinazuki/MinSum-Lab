"""Integrate all shifts, including the child savings at each parent step."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import floor
from pathlib import Path
from random import Random

from . import compact_cost, cover_dp, opt_cost, ratio, run
from .hard_random import exp_below
from .three_slots import Refined, ThreeSlots, fee, layers


def check_constants():
    def bounds(x):
        low = exp_below(x, 24)
        tail = exp_below(x, 25)-low
        return low, low+tail/(1-x/26)
    lo, hi = bounds(F(1))
    assert F(158, 100) < hi/(hi-1) <= lo/(lo-1) < F(159, 100)
    assert bounds(F(46, 100))[1] < F(159, 100)
    assert bounds(F(159, 100))[1] < 5
    assert bounds(F(15, 8))[0] > 6
    assert F(13, 100)+F(59, 100)**2/2 < F(316, 1000)


def audit():
    check_constants()
    lv, ctr, rng = layers(), Counter(), Random(11332027)
    l = lv[2].birth
    assert lv[3].bound == lv[3].cost == 1+lv[3].birth

    @lru_cache(None)
    def integrate(ws, k):
        if not any(ws):
            return F(0)
        if not ws[0]:
            return integrate(ws[1:], k)
        n, w = len(ws), sum(ws)
        opt = compact_cost(ws, [1]*n, k)
        if k == 1:
            return F(opt)
        p = Refined(k, lv)
        alloc = [F(0)]*n
        last = [-1]*n
        pairs = []

        def pair(a, t, g, y, delta, K):
            alpha = K*delta/(p.c*(p.beta+y+delta))
            assert 0 <= alpha <= g
            assert K*delta+p.c*g*max(0, 1-y-delta) == lv[k].cost*alpha
            pairs.append((a, t, g, alpha))
            for s in range(a, t+1):
                alloc[s] += alpha
                if alpha:
                    last[s] = t
            ctr["pairs"] += 1
            ctr["positive_pairs"] += int(alpha > 0)

        z = [p.feed(x, pair) for x in ws]
        W, M = p.table.mass, p.total
        assert all(0 <= x <= 1 for x in z)
        for s in range(1, n):
            assert alloc[s] <= W[s]
            ctr["capacities"] += 1
            T = last[s]
            if k != 3 or T < s:
                continue
            suffix = ws[s+1:T]
            V = sum(suffix)-max(suffix, default=0)
            noncross = [(g, a) for i, t, g, a in pairs if i > s and t <= T]
            assert all(g == a for g, a in noncross)
            assert sum(g for g, _ in noncross) == p.table.excess(2, s+1, T+1) >= V
            ctr["terminal_cuts"] += 1
            ctr["positive_terminal_mass"] += int(V > 0)
        dual = sum(a for _, _, _, a in pairs)
        assert dual <= opt-w
        expr = sum(W[t]*z[t] for t in range(n))
        expr += sum(p.c*g*max(0, 1-M[t+1]+M[a]) for a, t, g, _ in pairs)
        assert expr <= sum(p.allowances)+lv[k].cost*dual

        cuts = sorted({F(0), F(1)} | {(-x) % 1 for x in M})
        cost, hits, saving = F(0), [F(0)]*n, [F(0)]*n
        for left, right in zip(cuts, cuts[1:]):
            shift = (left+right)/2
            prob = right-left
            excess, start, old = F(0), 1, F(0)
            for t in range(1, n+1):
                if t == n or floor(M[t+1]+shift) > floor(M[t]+shift):
                    if t < n:
                        hits[t] += prob
                        excess += W[t]
                        saving[t] += prob*l*ws[t]
                    if start < t:
                        excess += integrate(ws[start:t], k-1)-(W[t]-W[start])
                    old, start = F(0), t+1
                else:
                    saving[t] += prob*l*(ws[t]-fee(old, ws[t]))
                    old += ws[t]
            cost += prob*excess
            ctr["shift_cells"] += 1
        assert hits == z
        if k == 3:
            for t in range(n):
                assert p.saved[t] <= saving[t]
                ctr["savings"] += 1
                ctr["used_savings"] += int(p.saved[t] > 0)
            assert cost <= expr+l*w-sum(saving)
        else:
            assert cost <= expr
            assert sum(p.allowances) == l*sum(fee(W[t], ws[t]) for t in range(n))
        assert opt <= cost+w <= lv[k].cost*opt
        ctr["calls"] += 1
        return cost+w

    worst, witness = F(1), ()
    def trial(ws, brute=False):
        nonlocal worst, witness
        exact = integrate(tuple(F(x) for x in ws), 3)
        opt = opt_cost(ws, 3)
        if brute:
            assert cover_dp(ws, 3).cost == opt
            ctr["overlap_dp"] += 1
        result = run(ws, ThreeSlots(rng))
        assert result.max_components <= 3
        assert result.cost >= opt
        if ratio(exact, opt) > worst:
            worst = ratio(exact, opt)
            witness = list(map(str, ws))
        ctr["traces"] += 1

    for n in range(1, 7):
        for ws in product((0, 1, 7), repeat=n):
            trial(ws, n <= 3)
    for _ in range(135):
        ws = [rng.choice((0, 1, 3, 100, 3000, F(1, 37))) for _ in range(rng.randrange(5, 12))]
        trial(ws)
    for ws in ((100000, 10, 12, 8, 9, 21, 0, 0, 0, 0, 0, 0, 0),
               (200, 1, 1, 0, 0, 60, 80, 2, 7, 0, 0, 0, 0),
               (1, 0, 0, 500, 1, 0, 0, 10, 0, 0)):
        trial(ws)
    for _ in range(60):
        xs = [None, (0, 0), (1, 5), 0, None, (0, 4), 1, 0, 0]
        assert run(xs, ThreeSlots(rng)).max_components <= 3
        ctr["mixed_batch_runs"] += 1
    assert ctr["used_savings"] and ctr["positive_terminal_mass"]
    return {"counts": dict(ctr), "rational_bound": str(lv[3].bound),
            "max_sample_ratio":str(worst), "witness":witness}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    save = parser.parse_args().save
    data = audit()
    path = Path(__file__).with_name("logs")/"three_slots.json"
    if save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
