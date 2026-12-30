"""Reproduce the two-arrival game checks with no floating point decisions."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
import json

from . import cover_dp, opt_cost, ratio, run
from .two_arrivals import TwoArrivals, ThirdArrival, competitive, enough


def piece(W, u, v, t, s):
    """Continuous upper cost and unrestricted lower envelope in one round."""
    assert 0 <= t < W and not enough(u, W)
    P, a, g, h = u+v+2*t, min(W, u), W+u, min(u, W-t)
    d = g-h
    lower = P+min(3*s, h+2*s, g+s)
    if enough(P, g):
        upper = P+g+s
    else:
        immediate = enough(P, a)
        delta = 0 if immediate else F(a, 5)
        assert 0 <= delta <= h <= d
        extra = a if immediate else a+v
        if s < delta:
            upper = P+3*s
        else:
            upper = P+extra+delta+2*s
            if s >= d:
                upper += g+v-(s-d)
    return upper, lower


def audit():
    rng = Random(71237)
    counts = Counter()
    modes = Counter()
    worst = (F(1), ())
    def check(xs, direct=False):
        nonlocal worst
        alg = TwoArrivals()
        try:
            result = run(xs, alg)
        except ThirdArrival:
            counts["excluded_traces"] += 1
            return
        opt = opt_cost(xs)
        if direct:
            assert opt == cover_dp(xs).cost
            counts["overlap_dp"] += 1
        assert competitive(result.cost, opt), (xs, result, opt)
        counts["traces"] += 1
        counts["steps"] += len(xs)
        modes.update(m for t, m in alg.events)
        r = ratio(result.cost, opt)
        if r > worst[0]:
            worst = r, tuple(map(str, xs))
    for W, u, v, t, s in product((0, 1, 3, 8, F(7, 2)), (0, 1, 2, 4, 9, 11),
                                  (0, 1, 4, 13, 40), (1, 2, 7), (1, 3, 11)):
        xs = [W,u]+[None]*(t-1)+[v]+[None]*(s-1)
        check(xs, s == t == 1)
    for _ in range(1500):
        xs = []
        for _ in range(rng.randint(1, 9)):
            W = rng.randint(0, 15)
            if rng.randrange(3):
                xs.append(W)
            else:
                xs.append((F(W, 3), F(2*W, 3)))
            xs.extend([None]*rng.randrange(12))
        check(xs)
    for W, u, v in product(range(1, 19), range(26), range(51)):
        if enough(u, W):
            continue
        for t in sorted({0,F(W,3),F(W,11),W-F(1,1000)}):
            h = min(u, W-t)
            d = W+u-h
            for s in sorted({0,F(min(W,u),5),h,d,d+1}):
                upper, lower = piece(W,u,v,t,s)
                assert competitive(upper,lower), (W,u,v,t,s,upper,lower)
                counts["breakpoints"] += 1
    # Integer points immediately on either side of xP = g.
    for k in (1, 2, 5, 18, 60, 300):
        W=10**k
        for u in (1, W//2, W, isqrt(2*W*W)):
            for q in (-1,0,1):
                v = isqrt(2*(W+u)**2)-u-2+q
                for s in (0,1,W+u-min(u,W-1)):
                    assert competitive(*piece(W,u,v,1,s))
                    counts["near_irrational"] += 1
    assert set(modes)=={"first-now","first-wait","second-now",
                        "pair-now","pair-later","second-wait"}
    assert counts["excluded_traces"] and counts["overlap_dp"]
    return {"seed":71237,"counts":counts,"modes":modes,
            "max_trace_ratio":str(worst[0]),"max_trace":worst[1]}


if __name__ == "__main__":
    print(json.dumps(audit(),ensure_ascii=False,indent=2))
