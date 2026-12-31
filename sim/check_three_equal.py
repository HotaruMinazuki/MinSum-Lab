"""Recompute the lower and upper certificates for THREE_EQUAL.md without an LP solver."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from . import cover_dp, opt_cost, run
from .sharp_number import R, Exact, linear, polynomial, LO, HI
from .three_wait import FourthArrival
from .three_equal import DELTA, SIGMA, TAU, H6, H, ThreeEqual, lines, second, plans


@dataclass(frozen=True)
class Node:
    n: int
    cost: int
    waits: tuple = ()

    def extend(self, more, write, symbols=""):
        periods = tuple((self.n+more,int(rate),name)
                        for rate,name in zip(symbols[::2],symbols[1::2],strict=True))
        return Node(self.n+more,self.cost+write,self.waits+periods)


def phase(start, names):
    a,b,c = names
    n = start.n
    yield "1",[start.extend(1,n+1)]
    yield "2",[start.extend(2,n+3)]
    yield "3",[start.extend(2,n+4,"3"+a)]
    yield "4",[start.extend(3,6)]
    yield "5",[start.extend(3,n+7,"3"+a)]
    first = start.extend(3,7,"3"+a)
    yield "6",[first,first.extend(0,n+3,"2"+b)]
    pair = start.extend(2,4,"3"+a)
    options = [pair,pair.extend(0,n+2,"2"+b)]
    yield "7",options+[pair.extend(1,3)]
    yield "8",options+[pair.extend(1,n+4,"3"+c)]
    next_pair = pair.extend(1,4,"3"+c)
    # In case 9 the fourth time variable is distinct from the second.
    last = "d" if a == "a" else "i"
    yield "9",options+[next_pair,next_pair.extend(0,n+3,"2"+last)]


def columns(node, word, keys):
    assert len(word) == node.n <= 9
    cost, stack, rates = 0, [], []
    for digit in word:
        j = int(digit)
        assert 0 <= j <= len(stack)
        mass = 1+sum(stack[j:])
        stack[j:] = [mass]
        cost += mass
        rates.append(j+1)
    out = [node.cost-R*cost]+[Exact(0) for _ in keys]
    for pos,h,k in node.waits:
        out[keys.index(k)+1] += h-R*rates[pos-1]
    return out


def lower():
    cert = {}
    for row in Path(__file__).with_name("logs").joinpath("three_equal.txt").read_text().splitlines():
        label, active, *choices = row.split()
        assert label not in cert
        cert[label] = (list(map(int,active)) if active != "-" else [],choices)
    tally = Counter()
    def check(key,nodes):
        active,choices = cert.pop(key)
        keys = sorted({k for node in nodes for _,_,k in node.waits})
        matrix = []
        for c in choices:
            pos,word = c.split(".")
            assert 0 <= int(pos) < len(nodes)
            matrix.append(columns(nodes[int(pos)],word,keys))
        rows = list(zip(*matrix))
        assert len(active)+1 == len(matrix)
        equations = [[Exact(1)]*(len(matrix)+1)]
        equations += [[*rows[j+1],Exact(0)] for j in active]
        coeff = linear(equations)
        assert min(coeff) >= 0 and sum(coeff) == 1
        diffs = [sum(a*b for a,b in zip(row,coeff,strict=True)) for row in rows]
        assert min(diffs) >= 0, (key,diffs)
        tally["cases"] += 1
        tally["witnesses"] += len(matrix)
        tally["tight_constants"] += int(diffs[0] == 0)
    for p in range(2):
        root = Node(3,7+p,((2,2,"x"),)*p+((3,2,"y"),))
        for i,options in phase(root,"abc"):
            key = str(p)+i
            if key in cert:
                check(key,options)
            else:
                assert i in ("5","7","8","9")
                base = options[-1] if i == "5" else options[1]
                for j,extra in phase(base,"fgh"):
                    check(key+j,options+extra)
    assert not cert
    return dict(tally)


def upper():
    assert Q("1.6481") < LO < R < HI < Q("1.6482")
    assert polynomial(R) == 0 and 0 < DELTA < TAU < SIGMA < 1
    assert H6 == 8-4*R-(2*R-3)*SIGMA-3*(R-1)*TAU
    counts = Counter()
    for stage in range(1,10):
        n = max(2,stage)
        offset = 3*int(stage==1)
        length = 1 if stage==1 else n
        for u in (0,1):
            f = lines(stage,(u,),())
            for t in (0,length):
                c = offset+u+2*t
                if t == length:
                    c += n+u+H.get(n+u,0)
                assert c <= min(p+R*j*t for j,p in f.items())
                counts["first"] += 1
            points = [0,Q(1,2),1] if stage==1 else sorted({0,Q(1,2),1,n-u,n})
            for v in (0,1):
                for a,b in zip(points,points[1:]):
                    side = Q(a+b,2)
                    corners = []
                    for t in (a,b):
                        delay,d = second(stage,u,v,t,side)
                        assert 0 <= delay <= d
                        f = lines(stage,(u,v),(t,))
                        for s in (0,delay,d):
                            c = offset+u+v+2*t+2*s+min(s,delay)
                            if s >= delay:
                                c += u+(v if delay else 0)
                            if s == d:
                                c += n+u+v+H.get(n+u+v,0)
                            assert c <= min(p+R*j*s for j,p in f.items()),(stage,u,v,t,s)
                            counts["second"] += 1
                        corners.append((t,d))
                    for z in (0,1):
                        for paired in ([False,True] if delay else [True]):
                            common = {"now","later","wait"} if n < 9 else {"now","later"}
                            for t,d in corners:
                                for s in ((delay,d) if paired else (0,delay)):
                                    options = plans(stage,u,v,z,t,s,delay,paired)
                                    common &= set(options)
                                    counts["corners"] += 1
                            if stage == 3 and u == v == z == 1:
                                assert 'wait' in common
                            assert common,(stage,u,v,z,a,b,paired)
                            counts["regions"] += 1
    return dict(counts)


def replay():
    counts, actions = Counter(), Counter()
    def check(xs, dp=False):
        policy = ThreeEqual()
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
    rng = Random(1648101)
    for _ in range(550):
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


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("lower", lower(), flush=True)
    print("upper", upper(), flush=True)
    print("replay", replay(), flush=True)
