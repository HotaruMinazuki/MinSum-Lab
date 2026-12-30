"""Non-additive prices, explicit arbitrary cover OPT, and payment reconstruction."""
from __future__ import annotations

import argparse
import json
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from bounds.schedules import convert, occurrences
from .general import General,run_tables
from .model import union, ratio
from .setopt import evaluate, rectangle_dp, set_dp


def pay(a, source, counts):
    """Check each group charge of GENERAL.md against one explicit witness."""
    actual = evaluate(a.rows,source)
    path = convert(a.batches,[frozenset(row) for row in source]).history
    cmp = evaluate(a.crows,path)
    assert cmp.build <= 2*actual.build and cmp.read <= actual.read
    buys = [row-old for row,old in zip(path,[frozenset()]+path)]
    spans = {}
    for start,end,s in occurrences(path):
        for t in range(start,end+1):
            spans[t,s] = (start,end)
    read_intervals = defaultdict(list)
    bucket = defaultdict(list)
    rents = Q(0)
    for x in a.atoms:
        if x.canceled or x.retire is None:
            continue
        # Input at frame x.issue precedes this activation.
        offer = next(((t,s) for t in range(x.issue+1,x.retire+1)
                      for s in buys[t] if s & x.oldest), None)
        if offer is None:
            s, = [s for s in path[x.issue] if s&x.oldest]
            start,end = spans[x.issue,s]
            assert start <= x.issue and end >= x.retire
            assert start <= x.start < x.end <= end+1
            read_intervals[start,s].append((x.start,x.end))
            rents += x.mass
            counts["service_charges"] += 1
        else:
            t,s = offer
            assert not x.mask & ~s
            f = a.snapshots[t][x.uid]
            bucket[t,s,f].append(x)
            counts["purchase_charges"] += 1
    for intervals in read_intervals.values():
        intervals.sort()
        assert all(u[1]<=v[0] for u,v in zip(intervals,intervals[1:]))
    assert a.alpha*rents <= cmp.read
    cost_per_buy = Counter()
    for (t,s,f), atoms in bucket.items():
        # Crucial check: a group's entire bill is required at only ONE event.
        event, = {x.event for x in atoms}
        at, = {x.retire for x in atoms}
        assert event is not None and at >= t
        mask = union(x.mask for x in atoms)
        assert a.crows[at][mask] <= a.crows[t][mask]
        cost_per_buy[t,s] += a.crows[t][mask]
        counts["joint_charges"] += int(len(atoms)>1)
    for (t,s),cost in cost_per_buy.items():
        assert cost <= a.kappa*a.crows[t][s]
    assert a.W <= a.B0 + a.P + rents + sum(cost_per_buy.values())
    assert a.B0 <= actual.build
    assert a.W <= Q(21,2)*actual.cost
    assert a.trace().cost <= 47*actual.cost + actual.read
    counts["comparators"] += 1
    return actual


def backup_sources(a,rng):
    """Exact singleton-component runs, full rewrites, and a redundant path."""
    singles,always,older = [],[],[]
    for row in a.rows:
        u=len(row)-1
        singles.append(tuple(1<<i for i in range(u.bit_length())))
        always.append((u,) if u else ())
        z = set(rng.sample(range(1,u+1),min(u,rng.randrange(6))))
        if older and rng.randrange(2):
            z.update(s for s in older[-1] if rng.randrange(2))
        if union(z) != u:
            z.add(u ^ union(z))
        older.append(tuple(sorted(z)))
    return [singles,always,older]


def run_case(rows,rng,counts,*,exact=False,check=True):
    a = run_tables(rows,check=check)
    result = a.trace()
    fresh = evaluate(rows,result.covers)
    assert fresh.cost == result.cost
    counts.update(a.stats)
    counts["atoms"] += len(a.atoms)
    counts["frames"] += len(rows)
    counts["cases"] += 1
    counts["strict_envelope_entries"] += sum(x<y for r,w in zip(a.crows, a.rows)
                                              for x,y in zip(r,w))
    for x in backup_sources(a,rng):
        pay(a,x,counts)
    if exact:
        opt = set_dp(rows)
        other = rectangle_dp(rows)
        assert opt.cost == other.cost
        pay(a,opt.covers,counts)
        pay(a,other.covers,counts)
        assert opt.cost <= fresh.cost
        counts["dual_exact_solvers"] += 1
        return ratio(fresh.cost,opt.cost)
    return Q(0)


def replace_extra(tail=75):
    ends = [50,49,48,18,19,70,69,68]
    w = [7*(e-t) for t,e in enumerate(ends)]
    rows = [[sum(w[j] for j in range(i+1) if m>>j&1)
             for m in range(2<<i)] for i in range(8)]
    rows += [[(x&15).bit_count()+bool(x>>4) for x in range(256)]]
    return rows + [[0]+[1]*255]*tail


def burst(large=False):
    n = 8 if large else 4
    w = [7*(27-2*i) for i in range(n)]
    rows = [[sum(w[j] for j in range(i+1) if m>>j&1)
             for m in range(2<<i)] for i in range(n)]
    return rows + [[0]+[1]*((1<<n)-1)]*(27 if large else 1)


def adversarial_table(rng,n,steps,variant):
    """New arbitrary bulk discounts persist and can only get stronger."""
    at = sorted(rng.randrange(steps) for _ in range(n))
    w = [rng.choice([0,1,2,3,6,9,11,21,49,98,100,212]) for _ in range(n)]
    pools = [(rng.randrange(1,1<<n),rng.randrange(1,80)) for _ in range(5)]
    tags = [rng.randrange(1,9) for _ in range(n)]
    discount = {}
    cap = 1<<18
    rows = []
    for t in range(steps):
        u = (1<<sum(b<=t for b in at))-1
        if u and rng.randrange(3)==0:
            j = rng.randrange(u.bit_length())
            w[j] = rng.randint(0,w[j])
            if rng.randrange(2):
                cap = rng.randint(0, min(cap, 100))
        if u and variant==1 and rng.randrange(2):
            d = rng.randint(1,u)
            discount[d] = max(discount.get(d,1),rng.randint(2,15))
        def weight(x):
            parts = [i for i in range(n) if x>>i&1]
            value = sum(w[i] for i in parts)
            if variant==0:
                value = max((w[i] for i in parts),default=0)
            elif variant==1:
                # A decreasing multiplicative factor on a nonnegative additive
                # function is subadditive, even for overlapping sets.
                divisor = max([1]+[k for d,k in discount.items() if x&d==d])
                value = (value+divisor-1)//divisor
            elif variant==2:
                value = sum(z for y,z in pools if x&y)
            elif variant==3:
                value = (sum(tags[i] for i in parts)+2)//3
            elif variant==4:
                value = 17*bool(x) + 17*int(x&7==7)
            return min(cap,value) if x else 0
        rows.append([weight(x) for x in range(u+1)])
    return rows


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--small",type=int,default=300)
    p.add_argument("--wide",type=int,default=400)
    p.add_argument("--seed",type=int,default=831848)
    p.add_argument("--out",type=Path)
    args = p.parse_args()
    rng = Random(args.seed)
    counts = Counter()
    for bad in [[(0,1,1,3)],[(0,4),(0,5)],[(0,1,2)]]:
        try:
            run_tables(bad)
        except ValueError:
            counts["invalid_rejected"] += 1
        else:
            raise AssertionError(bad)
    top = Q(0)
    worst = []
    fixed = [[(0,)], [(0,10),(0,10,11,1),(0,10,11,1)],
             [[0,17],[0,17,17,17],[0]+[17]*6+[34]], burst()]
    for x,y,z in product((0,1,2,7),repeat=3):
        fixed.append([(0,x), (0,x,y,z if z<=x+y else x+y)])
    for rows in fixed + [adversarial_table(rng,3 if i%100 else 4,4+i%2,i%6)
                         for i in range(args.small)]:
        r = run_case(rows,rng,counts,exact=True)
        if r>top:
            top,worst = r,rows
    special = replace_extra(tail=0)
    last = special[-1]
    packed = special+[last+[20000+x for x in last]]
    joint_base = special[:-1]
    joint_row = [0]+[9]*255
    joint = joint_base+[joint_row+joint_row[:1]+joint_row[1:]]*80
    # A free new item at the ninth insertion. Each nonempty collection
    # of older items is worth 9, changing two atoms into one bill.
    for rows in [replace_extra(),burst(True),packed,joint]:
        run_case(rows,rng,counts,check=False)
    for i in range(args.wide):
        n = rng.randrange(3,9)
        rows = adversarial_table(rng,n,rng.randrange(6,24),i%6)
        run_case(rows,rng,counts,check=n<=6)
    assert counts["replaces_extra"] and counts["cancellations"]
    report = dict(scope="finite checks only; all W/R comparisons exact",
                  seed=args.seed, small=args.small, wide=args.wide, counts=counts,
                  max_tested_ratio=str(top), witness=worst)
    out = json.dumps(report, indent=2)
    print(out)
    if args.out:
        args.out.write_text(out+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
