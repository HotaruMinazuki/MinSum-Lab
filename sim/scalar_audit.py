"""Differential checks for scalar deltas, sparse decreases and reads of length zero."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from .deadline import Deadline
from .model import members,ratio,union
from .scalar import Scalar


def items(c):
    """Inspect runtime representation, no complete version map in production."""
    result=[]
    for bank in c._stack:
        result.extend([bank.base] + ([bank.rider] if bank.rider else []))
        stack = [bank.heap] if bank.heap else []
        while stack:
            node = stack.pop()
            result.append(node.group)
            assert node.end<=bank.end
            assert node.rank==1+(node.right.rank if node.right else 0)
            assert (node.left.rank if node.left else 0)>=node.rank-1
            for child in (node.left,node.right):
                if child:
                    assert (node.end,node.group.first)<=(child.end,child.group.first)
                    stack.append(child)
    if c._archive:
        result.append(c._archive[1])
    return result


def check(history,counts):
    c = Scalar()
    ref = Deadline()
    prices,handles = [],[]
    old = {}
    steps=0
    for row in history:
        n,d=len(prices),len(row)-len(prices)
        assert d>=0
        for i,p in enumerate(row[:n]):
            if p<prices[i]:
                c.decrease(handles[i],handles[i].price-(prices[i]-p))
                prices[i]=p
        batch = (1<<len(row))-(1<<n)
        prices.extend(row[n:])
        weight = sum(row[n:]) if d else None
        out = c.tick(weight)
        if d:
            handles.extend([out.handle]*d)
        assert bool(d)==bool(out.handle)
        def value(mask):
            return sum(prices[b.bit_length()-1] for b in members(mask))
        steps+=1
        ref.advance(steps,batch,value)
        assert out.files==len(ref.files)
        charge=sum(value(x) for x in ref.files if x not in set(old.values()))
        assert out.build==charge and out.read==len(ref.files)
        made={}
        for plan in out.output:
            assert plan.uid not in old and plan.uid not in made
            x=union(old.pop(i) for i in plan.inputs)
            if plan.fresh:
                assert batch and not x & batch
                x|=batch
                batch=0
            assert x in ref.files and value(x)==plan.weight
            made[plan.uid]=x
        assert not batch
        old.update(made)
        assert len(old)==len(ref.files) and set(old.values())==set(ref.files)
        lots=items(c)
        assert len(lots)<=2*c.files and all(x.parent is None for x in lots)
        assert sum(x.live for x in lots)==sum(prices)
        assert set(lots)=={h._lot.root() for h in handles}
    assert c.stats.rounds==ref.stats.rounds and c.stats.skipped==ref.stats.skipped
    counts.update({k:v for k,v in asdict(c.stats).items() if not k.startswith(("peak","max"))})
    counts["cases"]+=1


def tiny(weights):
    prices=[]
    for w in weights:
        if w is not None:
            prices.append(w)
        yield tuple(prices)


def dropping(rng,n):
    row=[]
    for _ in range(n):
        for _ in range(rng.randrange(6)):
            if row:
                i=rng.randrange(len(row))
                row[i]*=rng.choice([0,0,1,Q(1,3),Q(5,6)])
        for _ in range(rng.choice([0,0,1,1,1,1,2,3,7])):
            row.append(rng.choice([0,Q(1,13),Q(1,3),2,5,8,21,144,987]))
        yield tuple(row)


def weighted(rng,n,counts):
    """Compare every weighted-query prefix against an independent tree DP."""
    c=Scalar()
    w,q=[],[]
    top=Q(1)
    pay=0
    universe=0
    files={}
    for _ in range(n):
        x=rng.choice((None,None,0,1,2,4,10,100,Q(1,5),Q(19,3)))
        read=rng.choice((0,0,0,1,2,7,60,Q(2,5),Q(1,10)))
        y=c.tick(x,reads=read)
        if x is not None:
            w.append(x)
            q.append(0)
            universe|=1<<(len(w)-1)
        if q:
            q[-1]+=read
        new=0
        for edit in y.output:
            mask=union(files.pop(i) for i in edit.inputs)
            if edit.fresh:
                new+=1
                mask|=1<<(len(w)-1)
            files[edit.uid]=mask
            assert edit.weight==sum(w[b.bit_length()-1] for b in members(mask))
        assert new==(x is not None) and union(files.values())==universe
        assert len(files)==y.files and y.read==len(files)*read
        pay+=y.cost
        # This DP accepts arbitrary nonnegative per-step query lengths.
        # Here we use a strict-stack witness upper bound, not a structure
        # claim about arbitrary dynamic prices.
        from .exact import _tree
        bound,_=_tree(w,q,fast=False)
        assert pay<=5*bound,(w,q,pay,bound)
        top=max(top,ratio(pay,bound))
        counts["variable_prefixes"]+=1
        counts["zero_demand"]+=int(read==0)
    return top


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    p=argparse.ArgumentParser()
    p.add_argument("--depth",type=int,default=5)
    p.add_argument("--random",type=int,default=400)
    p.add_argument("--demand",type=int,default=200)
    p.add_argument("--long",type=int,default=100000)
    p.add_argument("--out",type=Path)
    p.add_argument("--seed",type=int,default=62974453)
    args=p.parse_args()
    rng=Random(args.seed)
    counts=Counter()
    for w in product((None,0,Q(1,3),1,2,6),repeat=args.depth):
        check(tiny(w),counts)
    for _ in range(args.random):
        check(dropping(rng,rng.randint(3,60)),counts)
    top=max((weighted(rng,rng.randint(3,20),counts) for _ in range(args.demand)),default=1)
    c=Scalar()
    a=c.tick(Q(1,10**500))
    b=c.tick()
    assert a.read==b.read==1 and b.build==0 and c.stats.rounds+c.stats.skipped==2*10**500
    for h,v in [(a.handle,1),(None,0),(Scalar().tick(1).handle,0)]:
        try:
            c.decrease(h,v)
        except ValueError:
            counts["invalid_rejected"]+=1
        else:
            raise AssertionError((h,v))
    long=[]
    for mode in ("ascending","reverse","unit","alternating","zero"):
        c=Scalar()
        for t in range(args.long):
            price= (t+1 if mode=="ascending" else 3*(args.long-t) if mode=="reverse" else
                    1 if mode=="unit" else 0 if mode=="zero" else
                    1 if t%2 else 1<<40)
            c.tick(price)
        info=asdict(c.stats)
        roots=items(c)
        assert len(roots)<=2*c.files and sum(x.count for x in roots)==args.long
        assert c.stats.rounds <= 22*args.long
        info.update(mode=mode,roots=len(roots),files=c.files)
        long.append(info)
    data=dict(seed=args.seed,random=args.random,demand=args.demand,depth=args.depth,
              counts=counts,largest_variable_ratio_to_stack=str(top),long=long,
              note="Differential and finite checks only. Heap counts exclude output copies.")
    log=json.dumps(data,indent=2)
    print(log)
    if args.out:
        args.out.write_text(log+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
