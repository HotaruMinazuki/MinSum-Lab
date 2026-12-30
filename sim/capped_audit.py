"""Prefix, dual, peak and decreasing-weight checks for research/CAPS.md."""
from __future__ import annotations
import argparse
from fractions import Fraction as F
import json
from itertools import product
from random import Random

from .capped import Capped, Rank, Packed, peak_bound, _rank
from .model import KV, Decay, run, frames
from .verify import verify_dual, verify_kv_reads
from .exact import optimum


def audit(random_cases=1500):
    seed = 11017
    rng = Random(seed)
    alphabet = [None,0,F(1,4),1,3,16]
    stats = dict(seed=seed,peak=0,cases=0,ranks=0,orders=0,pure=0,
                 prefixes=0,dual_intervals=0,kv=0,declining=0,kv_gets=0,
                 exact=0,max_ratio=0,one_strict=0,two_strict=0)
    # The number of times an individual rank is visited before advancing
    # bounds the lifetime paid lineage. Test the packing code separately.
    for depth in range(1,13):
        stack = []
        for i in range(1,16001):
            width,level = _rank(i,depth)
            room = width-1
            n = 1
            while room:
                m,old = stack.pop()
                room -= m
                assert room >= 0
                n = max(n,old+1)
            assert n == level+1 <= depth
            stack.append((width,n))
            assert len(stack) <= peak_bound(i,depth)
            stats["ranks"] += 1
    def regular(seq,d,exact=True):
        ref = Capped(d,audit=True)
        path = run(seq,ref)
        stats["cases"] += 1
        stats["prefixes"] += len(seq)
        stats["one_strict"] += ref.ref_chosen
        stats["two_strict"] += ref.rank_chosen
        stats["peak"] = max(stats["peak"],path.max_components)
        dual = ref.one.dual()
        check = verify_dual(seq,dual)
        assert check.feasible,(seq,check)
        stats["dual_intervals"] += len(seq)*(len(seq)+1)//2
        cap = max(d,8)
        assert path.build == ref.build and path.read == ref.read
        assert ref.two.build <= d*ref.one.initial
        cost = value = m = 0
        prev = ()
        for f,s,y in zip(frames(seq),path.covers,dual,strict=True):
            m += int(bool(f.batch))
            assert len(s) <= 2*peak_bound(m,d)
            value += sum(y)
            cost += sum(f.weight(a) for a in set(s).difference(prev))+len(s)
            assert cost <= cap*value,(seq,d,f.t,cost,value)
            prev = s
        if exact:
            opt = optimum(seq).cost
            assert value <= opt and path.cost <= cap*opt
            stats["max_ratio"] = max(stats["max_ratio"],float(path.cost/opt) if opt else 0)
            stats["exact"] += 1
        return ref

    for i,seq in enumerate(product(alphabet,repeat=4)):
        regular(seq,1+i%10)
    for i in range(random_cases):
        seq = [rng.choice(alphabet+[(0,2,5),F(3,2),F(1,101),5,100])
               for _ in range(rng.randint(1,24))]
        n = sum(bool(x is not None) for x in seq)
        regular(seq,1+rng.randrange(12), n<=12)
    for i in range(1,7):
        seq = [F(1,10**(i*8)),None,None,0,2,0,2,None]
        r = regular(seq,i)
        assert r.one.skipped > 10**(i*8-1)
        stats["pure"] += 1
    for d in (2,4,8):
        # Without a cap the separated reference has one file per batch.
        for n in (18,66,260):
            xs = [10**8]*n
            a = regular(xs,d,False)
            assert len(a.prev) == n
            stats["orders"] += 1
    for i in range(max(random_cases//2,120)):
        n = rng.randint(2,8)
        seq = []
        kv = (i%2==0)
        for t in range(1,n+1):
            size = rng.randint(1,12)
            j = rng.randrange(4)
            if rng.randrange(6)==0:
                seq.append(None)
            elif kv:
                seq.append(KV.delete(j) if rng.randrange(5)==0 else
                      KV(j,size,expires=t+rng.randint(0,6),tombstone=rng.randint(0,1)))
            else:
                seq.append(Decay(size,((t+rng.randint(1,6),rng.randint(0,size)),)))
        d = rng.randint(1,6)
        pol = Packed(d,audit=True)
        path = run(seq,pol)
        assert path.cost <= (4*d+1)*optimum(seq).cost
        assert path.max_components <= peak_bound(pol.count,d)
        if kv:
            stats["kv_gets"] += verify_kv_reads(seq,path.covers)
            stats["kv"] += 1
        else:
            stats["declining"] += 1
        stats["exact"] += 1
        stats["prefixes"] += len(seq)
    return stats


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--random",type=int,default=1500)
    args = a.parse_args()
    print(json.dumps(audit(args.random),indent=2))
