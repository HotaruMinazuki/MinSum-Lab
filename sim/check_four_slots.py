"""Recheck descent inequalities, suffix charges and exact integration. No floats."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random

from . import compact_cost, cover_dp, run
from .check_reset import exp_above, integrator
from .exact import _tree
from .four_slots import FourSlots, parameters
from .hard_random import exp_below
from .three_slots import Refined


def constants():
    low, high, a, h = map(F, ("1.99", "1.992", ".27", ".304"))
    assert exp_above(high) < F("7.34") and exp_above(F(".688")) < low
    assert low/F("7.34") > a and low**2/(2*F("7.34")) > F(".26")
    assert 1+(1-low/2)/(low-1) < F("1.02")
    assert (low-1)*(low-(low-1)/2)/F("1.02") > F("1.4")
    maxima = [F(0), F(0)]
    for i in range(200):
        l, u = F(i, 100), F(i+1, 100)
        d = low/exp_above(high-l)
        D = high/exp_below(max(0, low-u))
        B = d*(low-D/2)/F("1.02")
        m = l*l if l >= 2*h else 4*h*(l-h)
        for j in (0, 1):
            if u <= d+a*j:
                continue
            assert m > 0 and B > 0
            score = (high*(u-d-a*j))**2/(4*B*m)
            maxima[j] = max(maxima[j], score)
    for j, (parts, size, limit) in enumerate(((F(4, 5), 2, F(".075")),
                                              (F(1, 5), 9, F(".001")))):
        assert maxima[j] < limit
        # min over w>=0 of 1.4 w^2 + t (P-(j+1)w)_+^2
        t = F(".26")/(j+1)
        assert parts/(1/t+(j+1)**2/F("1.4")) > size*limit
    return [str(F(int(q*10**7)+1, 10**7)) for q in maxima]


def suffix_ledger(ws, lv, count, k=4):
    """Use an independent optimal stack, including at zero-weight insertions."""
    p = Refined(k, lv)
    pairs = []
    def add(a, t, g, y, delta, K):
        alpha = K*delta/(p.c*(p.beta+y+delta))
        assert 0 <= alpha <= g
        if g:
            pairs.append((a, t, g, alpha))

    for x in ws:
        p.feed(x, add)
    W = p.table.mass
    for s in range(1, len(ws)):
        crossing = [(a, t, g, x) for a, t, g, x in pairs if a <= s <= t and x]
        if not crossing:
            continue
        count["active_cuts"] += 1
        assert sum(x for _, _, _, x in crossing) <= W[s]
        T = max(t for _, t, _, _ in crossing)
        if T == s:
            continue
        vals = ws[s+1:T+1]
        opt, offsets = _tree(vals, [1]*len(vals), k-1, fast=False)
        rewrites = [sum(start <= i < end for end, start in enumerate(offsets))
                    for i in range(len(vals))]
        right = [(g, x) for a, t, g, x in pairs if a > s and t <= T]
        assert all(g == x for g, x in right)
        assert sum(g for g, _ in right) == opt-sum(vals)
        assert sum(v*r for v, r in zip(vals, rewrites)) == opt-sum(vals)
        assert rewrites.count(0) <= k-1 and sum(x <= 1 for x in rewrites) <= k*(k+1)//2-1
        for i in range(s+1, T+1):
            g_mass = sum(g for a, t, g, _ in pairs if i <= a and t <= T)
            assigned = sum(ws[a]*rewrites[a-s-1] for a in range(i, T+1))
            assert g_mass <= assigned
        for j in (0, 1):
            h = next(i for i, r in enumerate(rewrites) if r <= j)
            assert offsets[h] == 0
            start = s+1+h
            selected = [(a, x) for a, t, _, x in crossing if t >= start]
            for a in range(1, s+1):
                value = sum(g for i, t, g, _ in pairs
                            if a <= i <= s and start <= t <= T)
                assert value <= (j+1)*(W[s+1]-W[a])
                count["suffix_inequalities"] += 1
            tail = max(F(0), sum(x for _, x in selected)-(j+1)*ws[s])
            left = sum((W[s]-W[a])*x for a, x in selected)
            assert 2*(j+1)*left >= tail**2
            count["positive_tail_terms"] += int(tail > 0)
            for a, _ in selected:
                assert (p.total[s]-p.total[a])*W[s] >= p.q*(W[s]-W[a])


def audit():
    values = constants()
    lv, rng, stats = parameters(), Random(448791), Counter()
    visit = integrator(lv, stats)
    assert lv[4].bound == lv[4].cost < F("2.306153")
    def trial(ws, brute=False):
        xs = tuple(map(F, ws))
        visit(xs, 4)
        if brute:
            assert cover_dp(ws, 4).cost == compact_cost(ws, [1]*len(ws), 4)
            stats["overlap_dp"] += 1
        if any(xs):
            start = next(i for i, w in enumerate(xs) if w)
            suffix_ledger(xs[start:], lv, stats)
        assert run(xs, FourSlots(rng)).max_components <= 4
        stats["inputs"] += 1

    for n in range(1, 7):
        for ws in product((0, 1, 9), repeat=n):
            trial(ws, n <= 3)
    for _ in range(160):
        trial([rng.choice((0, 1, 1, 3, F(1, 83), 100, 10000))
               for _ in range(rng.randrange(7, 14))])
    for mult in (10, 100, 10000):
        trial([mult**3, mult, 3, 2, 1, 1, 0, 1, 1, 0, 0, 0, 100])
        trial([mult**4, mult**2, mult, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0])
        trial([mult**3, mult**2, mult**2, mult**2, mult, mult, 1, 1, 1, 1, 0, 0, 0])
    for _ in range(32):
        x = [None, (0, 0), (3, 9), (1, 0, 8), 1, None, 0, 1, 0, 0, 0]
        assert run(x, FourSlots(rng)).max_components <= 4
        stats["mixed_batches"] += 1
    assert stats["positive_tail_terms"] and stats["positive_savings"]
    return {"counts": dict(stats), "bound": str(lv[4].cost),
            "upper_grid_scores": values}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("logs")/"four_slots.json"
    if parser.parse_args().save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
