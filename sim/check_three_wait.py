"""Finite certificates for the two bounds in research/THREE_WAIT.md."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from . import cover_dp, opt_cost, run
from .three_wait import FourthArrival, R, ThreeWait, plans, prices, reserve, second


# Order: fourth arrival full, fifth arrival full, full after the fifth
# with no earlier pair, then three outcomes after a paid fifth arrival.
DUAL = [
    ("6*0012 22*0101", "6*0012 6*0101 16*0001"),
    ("6*00123 22*01012", "6*00123 6*01012 16*00012"),
    ("23*01011 1*01230 4*00120", "1*00121 6*01011 16*00011 5*00120"),
    ("2*012345 2*001234 24*010123", "6*001234 6*010123 16*000123"),
    ("23*010121 1*012340 4*001230", "1*001231 16*000121 5*001230 6*010121"),
    ("6*010121 6*001230 16*010120", "6*010121 6*001230 16*000120")
]


def tree(word):
    cost, levels, stack = 0, [], []
    for digit in word:
        j = int(digit)
        assert 0 <= j <= len(stack)
        new = 1+sum(stack[j:])
        stack[j:] = [new]
        cost += new
        levels.append(j+1)
    return cost,levels


def lower():
    rows = []
    for k,(n,writing,rate) in enumerate([(4,11,0),(5,13,0),(5,14,3),(6,13,0),
                                         (6,17,3),(6,20,2)]):
        for p in range(2):
            weights = [0]*n
            amount = total = 0
            for atom in DUAL[k][p].split():
                times, word = atom.split("*")
                m = int(times)
                assert len(word) == n and m > 0
                b, counts = tree(word)
                total += b*m
                amount += m
                weights = [x+m*y for x,y in zip(weights,counts,strict=True)]
            assert amount == 28 and total <= 17*(writing+p)
            assert weights[2] <= 34 and (not p or weights[1] <= 34)
            assert not rate or weights[-1] <= 17*rate
            rows.append((writing+p,total,weights))
    # The two counterfactual continuations share both earlier waits.
    for p in range(2):
        old = (p, 1+p)
        def profile(word):
            b,h = tree(word)
            total = b+sum(x*y for x,y in zip(old,h[1:3]))+3*h[-1]
            return total, h[1] if p else 0, h[2], h[-1]
        base = ["01011","00120","01010"] if not p else ["00011","00120","01010","00010"]
        target = [(p,1,2),(p,2,1)]+([(2,1,1)] if p else [])+[(p,1,1)]
        for word, rr in zip(base,target,strict=True):
            assert profile(word) == (15+3*p,*rr)
        prefix = "00012" if p else "01012"
        for h in (1,2):
            word = prefix+str(h-1)
            assert profile(word) == (17+3*p,p,1,h)
            assert tree(word)[1][4] == 3
        b,levels = tree(prefix+"3")
        assert levels[4] == 3 and b+1+2*p == 9+3*p
    # Isolate the larger root and check the signs used in both branches.
    lo,hi = Q(1639327,10**6),Q(1639328,10**6)
    def poly(t):
        return 45*t*t-100*t+43
    assert poly(lo) < 0 < poly(hi) and 90*lo > 100
    assert hi < Q(28,17) and 3*hi < 5 and 8*lo > 13
    assert 3*(lo-1)*(2*lo-3) >= 2-lo
    return {"direct": rows, "root_interval": [str(lo),str(hi)]}


def upper():
    counts = Counter()
    for stage in range(1,10):
        n = max(stage,2)
        special = stage == 1
        initial = 0 if special else reserve(n)
        origin = 3*int(special)
        length = 1 if special else n
        for u in range(2):
            f1 = prices(n,special,(u,),())
            for t in (0,length):
                alg = origin+u+2*t
                if t == length:
                    alg += n+u+reserve(n+u)
                assert alg <= initial+R*min(p+j*t for j,p in f1.items())
                counts["first_ends"] += 1
            points = ([Q(0),Q(1,2),Q(1)] if special else
                      sorted({Q(0),Q(1,2),Q(1),Q(n-u),Q(n)}))
            for v in range(2):
                for a,b in zip(points,points[1:]):
                    # All inequalities are closed on each side of a switch.
                    delay = second(n,special,u,v,(a+b)/2)[0]
                    corners = []
                    for t in (a,b):
                        _,d = second(n,special,u,v,t)
                        assert 0 <= delay <= d
                        f = prices(n,special,(u,v),(t,))
                        for s in (Q(0), delay, d):
                            alg = origin+u+v+2*t+2*s+min(s,delay)
                            if s >= delay:
                                alg += u+(v if delay else 0)
                            if s == d:
                                alg += n+u+v+reserve(n+u+v)
                            assert alg <= initial+R*min(p+j*s for j,p in f.items()), (stage,u,v,t,s)
                            counts["second_ends"] += 1
                        corners.append((t,d))
                    for z in range(2):
                        for paired in ([False,True] if delay else [True]):
                            common = {"now","later","wait"} if n < 9 else {"now","later"}
                            for t,d in corners:
                                for s in ((delay,d) if paired else (Q(0),delay)):
                                    actions = plans(n,special,u,v,z,t,s,delay,paired)
                                    common &= set(actions)
                                    counts["terminal_corners"] += 1
                            assert common, (stage,u,v,z,a,b,paired)
                            counts["regions"] += 1
                            counts["common_"+sorted(common)[0]] += 1
    return dict(counts)


def replay():
    counts, actions = Counter(), Counter()
    def check(xs, dp=False):
        policy = ThreeWait()
        try:
            online = run(xs, policy, keep=True)
        except FourthArrival:
            counts["over_limit"] += 1
            return
        distance = 0
        for batch, cover in zip(xs, online.covers, strict=True):
            distance += batch is not None
            assert distance <= 3
            if len(cover) <= 1:
                distance = 0
        off = opt_cost(xs)
        if dp:
            assert cover_dp(xs).cost == off
            counts["arbitrary_dp"] += 1
        assert online.cost <= R*off, (xs, online.cost, off)
        counts["legal"] += 1
        counts["frames"] += len(xs)
        actions.update(m for _,m in policy.events)

    for w in (Q(1,3), Q(7,2), 8):
        for xs in product((None,0,w),repeat=6):
            check(xs,sum(x is not None for x in xs)<=3)
    rng = Random(650039)
    for _ in range(1600):
        unit = Q(rng.randint(1,60),rng.randint(1,5))
        xs = []
        for _ in range(rng.randint(2,12)):
            xs += [rng.choice((unit,0,(unit/4,3*unit/4)))]+[None]*rng.randrange(12)
        check(xs)
    # Long zero gaps, then repeated bursts of three, reaching n>=9.
    for unit in (4, 7, 11):
        for pattern in product((0,unit),repeat=3):
            xs = [unit,unit,unit]+[None]*(unit+1)
            for j in range(5):
                xs += list(pattern if j%2 else (unit,)*3)+[None]*(24*unit)
            check(xs)
    assert all(actions[m] > 0 for m in ("now","wait","later","three","two","one","delay"))
    return {"counts":dict(counts),"actions":dict(actions)}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = {"upper":upper(),"lower":lower(),"replay":replay()}
    path = Path(__file__).with_name("logs")/"three_wait.json"
    s = json.dumps(data, sort_keys=True, indent=2)+"\n"
    if parser.parse_args().save:
        path.write_text(s,encoding="utf8",newline="\n")
    else:
        assert s == path.read_text(encoding="utf8")
    print(data["upper"],data["replay"])


if __name__ == "__main__":
    main()
