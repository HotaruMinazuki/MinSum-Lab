"""Replay and independent price-line tests for the arbitrary-weight three-arrival rule."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

from . import cover_dp, opt_cost, run
from .three_equal import paths
from .three_prices import ThreePrices, FourthArrival, sign, X, polynomial, offsets


def compare_offsets():
    checked = 0
    for u,v,t in product((Q(0), Q(1,7), Q(2,5), Q(1),Q(5,4),Q(2)), repeat=3):
        if t > 1:
            continue
        d = 1+u-min(u,1-t)
        for s in (Q(0),d/5,min(u,1-t),d/2,d):
            if not 0 <= s <= d:
                continue
            l,f = offsets(u,v,t,s)
            alt = {}
            for cost,(first,second,last) in paths((1,),(u,v,0)):
                p = cost+first*t+second*s-(u+v+2*t)
                alt[last] = min(p,alt.get(last,p))
            assert alt == f and min(alt.values()) == l, (u,v,t,s,alt,f)
            checked += 1
    return checked


def replay():
    counts,actions = Counter(),Counter()
    def check(xs, dp=False, critical=False):
        policy = ThreePrices()
        try:
            online = run(xs,policy)
        except FourthArrival:
            assert not critical
            counts["excluded"] += 1
            return
        distance = 0
        for arrival,cover in zip(xs,online.covers,strict=True):
            distance += arrival is not None
            assert distance <= 3
            if len(cover) <= 1:
                distance = 0
        off = opt_cost(xs)
        if dp:
            assert off == cover_dp(xs).cost
            counts["arbitrary_dp"] += 1
        assert sign(off-online.cost,off) >= 0, (xs[:10],online.cost,off)
        counts["legal"] += 1
        counts["frames"] += len(xs)
        counts["box_inputs"] += int(critical)
        actions.update(name for _,name in policy.events)

    for xs in product((None,0,Q(7,2),11),repeat=5):
        check(xs, sum(x is not None for x in xs) <= 3)
    rng = Random(128010)
    for _ in range(1250):
        xs = []
        for _ in range(rng.randrange(1,10)):
            u = Q(rng.randrange(250),rng.randrange(1,8))
            xs += [rng.choice((u,0,(u/4,3*u/4)))]+[None]*rng.randrange(15)
        check(xs)
    # Exercise delayed consolidation from all three second-arrival modes.
    for u,v,w in ((334,0,92),(1,311,53),(200,0,0)):
        check([1000,u,v,w]+[None]*1500)
    # Enter the very narrow algebraic sector on actual discrete frames.
    for u,v,s in ((3950,4170,1),(3950,4170,1900),(3950,4200,1),(3968,4190,1)):
        for w in (0,9000,23000):
            check([10000,u,v]+[None]*(s-1)+[w]+[None]*10000,critical=True)
    for action in ("box.now","box.later","box.none","critical.now","critical.three",
                   "critical.full","third.now","third.three","third.later","third.full"):
        assert actions[action], action
    return dict(counts),dict(actions)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert polynomial(X)<0<polynomial(Q("0.75327"))
    print("offsets:", compare_offsets(),flush=True)
    print("replay:", replay())
