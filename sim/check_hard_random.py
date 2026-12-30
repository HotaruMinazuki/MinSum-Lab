"""Exact shift integration and packing checks for the hard-k theorem."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import floor
from random import Random

from . import compact_cost, cover_dp, opt_cost, ratio, run
from .hard_random import RandomK, Table, Progress, parameters


def exact_integrator(layers, counts):
    @lru_cache(None)
    def integrate(ws,k):
        # Integrate over every shift cell. A full merge at t starts a new gap
        # at t+1. Gaps use fresh coins and may be integrated independently.
        if not any(ws):
            return F(0)
        if not ws[0]:
            return integrate(ws[1:],k)
        n = len(ws)
        w = sum(ws)
        opt = compact_cost(ws,[1]*n,k)
        if k == 1:
            return F(opt)
        data = Progress(k,layers)
        c, beta = data.c, data.beta
        sums, pairs = [F(0)]*n, []
        def check(a,t,g,y,d,K):
            assert g >= 0 and 0 <= d <= max(0,1-y)
            alpha = K*d/(c*(beta+y+d))
            assert 0 <= alpha <= g
            assert K*d+c*g*max(0,1-y-d) == layers[k].cost*alpha
            pairs.append((a,t,g,alpha))
            for s in range(a,t+1):
                sums[s] += alpha
            counts["pairs"] += 1
            counts["positive_duals"] += int(alpha > 0)
        z = [data.feed(value,check) for value in ws]
        W = data.table.mass
        assert all(0 <= a <= 1 for a in z)
        assert all(sums[i] <= W[i] for i in range(n))
        counts["point_capacities"] += n-1
        alpha_sum = sum(x[3] for x in pairs)
        assert alpha_sum <= opt-w
        total = data.total
        expr = sum(W[t]*z[t] for t in range(n))
        for a,t,g,_ in pairs:
            expr += c*g*max(0,1-total[t+1]+total[a])
        assert expr <= layers[k].growth*w+layers[k].cost*alpha_sum
        cuts = sorted({F(0),F(1)} | {(-m)%1 for m in total})
        expected = F(0)
        hits = [F(0)]*n
        for l,r in zip(cuts,cuts[1:]):
            theta, prob = (l+r)/2, r-l
            excess, start = F(0), 1
            for t in range(1,n+1):
                if t == n or floor(total[t+1]+theta)>floor(total[t]+theta):
                    if t < n:
                        hits[t] += prob
                        excess += W[t]
                    if start < t:
                        excess += integrate(ws[start:t],k-1)-(W[t]-W[start])
                    start = t+1
            expected += prob*excess
            counts["shift_cells"] += 1
        assert hits == z
        assert expected <= expr+layers[k-1].birth*w
        assert opt <= expected+w <= layers[k].bound*opt
        counts["calls"] += 1
        return expected+w
    return integrate


def yao_two(p, m):
    # One b=p block followed by N zero-weight insertions. Anchor weighs one.
    # If the anchor is not rewritten, there is exactly one available slot.
    # At each zero, rewriting it for price 1 or paying b to retain the slot
    # suffices for a lower bound even if all post-purchase costs are waived.
    value = F(0)
    for _ in range(m):
        value = min(F(1),p+(1-p)*value)
    assert value == 1-(1-p)**m
    offline = F(0)
    for i in range(m,0,-1):
        if i == m:
            offline = min(1,p*i)
        else:
            offline = p*min(1,p*i)+(1-p)*offline
    return value, offline+p


def audit(seed=75649):
    rng, counts = Random(seed), Counter()
    layers = parameters(9)
    integrate = exact_integrator(layers, counts)
    worst = {}
    def trial(ws,k,overlap=False,paths=1):
        opt = opt_cost(ws,k)
        if overlap:
            assert cover_dp(ws,k).cost == opt
            counts["overlap_dp"] += 1
        exact = integrate(tuple(F(x) for x in ws if x is not None),k)
        assert opt <= exact <= layers[k].bound*opt
        if k not in worst or ratio(exact,opt)>worst[k][0]:
            worst[k] = (ratio(exact,opt), ws)
        for _ in range(paths):
            path = run(ws,RandomK(k,rng,layers=layers))
            assert opt <= path.cost and path.max_components <= k
            counts["sampled_paths"] += 1
            counts["frames"] += len(ws)
        counts["instances"] += 1

    for k in (2,3,4):
        for n in range(1,6):
            for ws in product((0,1,4),repeat=n):
                trial(ws,k,n<=3)
        for ws in ((1,1,0,2),(3,0,0,0),(0,0,1,0),(0,1,4,1)):
            trial(ws,k,True)
    for k in range(1,8):
        for ws in ((),(None,None),(None,0,0,0),(10**150,1,0,0,1,10**175,0),
                   (F(1,10**140),F(1,3),F(1,10**176),0,0,0,0),
                   (9,2,0,0,None,None,1,0)):
            trial(ws,k,paths=3)
        for _ in range(22):
            ws = tuple(rng.choice((None,0,1,3,11,29)) for n in range(rng.randrange(4,11)))
            trial(ws,k,paths=4)
        for split in ([(2,1),None,0,(0,0),1,None], [None,(1,2,3),(0,4),None,1]):
            singles = [sum(a) if isinstance(a,tuple) else a for a in split]
            a = run(split,RandomK(k,Random(800),layers=layers))
            b = run(singles,RandomK(k,Random(800),layers=layers))
            assert a.cost == b.cost and a.max_components == b.max_components
            counts["batch_equivalences"] += 1
    # Explicit geometric finite subproblems, only a check of the limiting argument.
    finite = {}
    for v in (4,10,25,50,100,200):
        online, off = yao_two(F(1,v),8*v)
        finite[v] = str((online/off*10**8).__floor__())+' / 100000000'
    return {"seed":seed,"counts":counts,
            "rational_upper":{j:str(layers[j].bound) for j in range(1,len(layers))},
            "max_expected_ratios":{k:{"ratio":str(r),"w":[str(x) for x in ws]}
                                   for k,(r,ws) in sorted(worst.items())},
            "k2_one_stage_lower_rounded_down":finite}


if __name__ == "__main__":
    print(json.dumps(audit(),indent=2))
