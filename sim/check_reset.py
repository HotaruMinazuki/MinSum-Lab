"""Rational finite-capacity bounds and exact integration of nested reset fees."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import ceil, floor
from pathlib import Path
from random import Random

from . import compact_cost, run
from .hard_random import Layer, exp_below
from .three_slots import Refined, ThreeSlots, layers


def exp_above(x):
    assert 0 <= x < 34
    a = exp_below(x, 32)
    return a+(exp_below(x, 33)-a)/(1-x/34)


def params(k):
    lv = list(layers())
    scale = 10**12
    for j in range(4, k+1):
        c = lv[-1].cost
        m = min(F(1), c-1)
        inc = F(ceil(scale*c/(exp_below(c, 32)-1)), scale)
        beta = inc/c
        h = F(floor(scale*c/exp_above(c)/(1+1/m)**(j-2)), scale)
        q = F(ceil(scale*beta*exp_above(c-1-h)), scale)
        assert c >= F(199, 100) and q >= inc
        lv.append(Layer(c+inc, lv[-1].birth+q, beta, q))
    return tuple(lv)


def audit():
    lv, rng, stats = params(8), Random(30481), Counter()
    assert F(199, 100)/exp_below(F(199, 100)) < F(28, 100)
    assert exp_below(F(92, 100)) > F(5, 2)
    assert exp_below(F(52, 100)) > F(5, 3)
    assert lv[4].bound < F(238962, 100000)

    visit = integrator(lv, stats)
    return run_grid(lv, stats, rng, visit)


def integrator(lv, stats):
    @lru_cache(None)
    def visit(ws, k):
        n = len(ws)
        if not any(ws):
            return F(0), (F(0),)*n
        if not ws[0]:
            cost, growth = visit(ws[1:], k)
            return cost, (F(0),)+growth
        opt = compact_cost(ws, [1]*n, k)
        if k == 1:
            return opt, (F(0),)*n
        p = Refined(k, lv)
        cap, g = [F(0)]*n, [F(0)]*n
        def record(a, t, value, y, delta, mass):
            alpha = mass*delta/(p.c*(p.beta+y+delta))
            assert 0 <= alpha <= value
            g[t] -= mass*delta
            for s in range(a, t+1):
                cap[s] += alpha
            stats["positive_pairs"] += int(alpha > 0)

        z = [p.feed(w, record) for w in ws]
        W, M = p.table.mass, p.total
        for t in range(n):
            assert cap[t] <= W[t]
            g[t] += W[t]*z[t]
            assert 0 <= g[t] <= p.allowances[t]
        cuts = sorted({F(0), F(1)} | {(-x) % 1 for x in M})
        cost = W[n]+sum(W[t]*z[t] for t in range(n))
        child = [F(0)]*n
        refunds = [F(0)]*n
        for lo, hi in zip(cuts, cuts[1:]):
            start, u = 1, (lo+hi)/2
            for t in range(1, n+1):
                merge = t == n or floor(M[t]+u) != floor(M[t+1]+u)
                if p.history_reset and t < n:
                    mass = F(0) if merge else W[t]-W[start]
                    refunds[t] += (hi-lo)*max(0, lv[k-1].birth*ws[t]-mass)
                if not merge:
                    continue
                if start < t:
                    sub, growth = visit(ws[start:t], k-1)
                    cost += (hi-lo)*(sub-W[t]+W[start])
                    for i, fee in enumerate(growth, start):
                        child[i] += (hi-lo)*fee
                start = t+1
            stats["cells"] += 1
        for t in range(n):
            assert p.saved[t]+child[t] <= lv[k-1].birth*ws[t]
            if p.history_reset and t:
                assert refunds[t] == p.saved[t]
                assert z[t] == 1 or p.allowances[t] == g[t]
                stats["exact_refunds"] += 1
                stats["earlier_resets"] += int(refunds[t] > z[t]*lv[k-1].birth*ws[t])
            if k >= 4:
                stats["capacities"] += 1
                stats["positive_savings"] += int(p.saved[t] > 0)
            g[t] += child[t]
            assert 0 <= g[t] <= min(W[t], lv[k].birth*ws[t])
        assert opt <= cost <= W[n]+lv[k].cost*(opt-W[n])+sum(g)
        assert cost <= lv[k].bound*opt
        return cost, tuple(g)

    return visit


def run_grid(lv, stats, rng, visit):
    def trial(ws, k):
        visit(tuple(map(F, ws)), k)
        pol = ThreeSlots(rng, _k=k, _lv=lv)
        assert run(ws, pol).max_components <= k
        stats["inputs"] += 1

    for ws in product((0, 1, 13), repeat=6):
        trial(ws, 4)
    for k in range(4, 9):
        for _ in range(24):
            trial([rng.choice((0, 1, 2, 101, 10000, F(1, 31))) for _ in range(k+5)], k)
        trial([100000]+[2**i for i in range(k)]+[1]*4+[0]*6, k)
    assert stats["positive_savings"]
    return {"counts":dict(stats), "bounds":[str(x.bound) for x in lv[4:]]}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("logs")/"reset.json"
    if parser.parse_args().save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
