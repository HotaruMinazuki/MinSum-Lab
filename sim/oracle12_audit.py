"""Check the interval oracle, exact covers and the independent comparison ledger."""
from __future__ import annotations

import argparse
from collections import Counter,defaultdict
from dataclasses import asdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from bounds.schedules import convert,occurrences
from .general_audit import backup_sources
from .model import members,ratio,union,validate
from .oracle12 import Suffix12,from_tables,screen
from .setopt import set_dp,rectangle_dp,evaluate


def check_rows(rows):
    """Fully check R1-R3 in the original space, before rounding or projections."""
    old = [0]
    cuts = []
    for row in rows:
        u = len(row)-1
        assert not u&(u+1) and len(old)<=len(row) and min(row)==row[0]==0
        assert all(row[x]<=v for x,v in enumerate(old))
        if len(old)<len(row):
            cuts.append(u)
        for x,p in enumerate(row):
            if x<u:
                assert all(row[x&~c]<=p for c in cuts)
            for y,q in enumerate(row[:x]):
                assert row[x|y]<=p+q
        old = row


def deals(rng,n,steps,mode):
    """Close an arbitrary persistent list of offers under suffixes and unions.

    The closure is for exact sets. No free removal of unwanted items.
    An exceptional full-set offer must gain all its suffix offers as soon
    as the universe grows. This also enforces R3 for former universes.
    """
    at = sorted(rng.randrange(steps) for _ in range(n))
    table,cuts = [0],[0]
    rows = []
    for t in range(steps):
        u = (1<<sum(b<=t for b in at))-1
        old = len(table)-1
        if old<u:
            cuts.append(u)
            table.extend([10**20]*(u-old))
            for b in members(u-old):
                table[b] = rng.choice((0,1,5,12,17,130,700)) if mode!=2 else Q(rng.randrange(40),7)
        if u:
            for _ in range(rng.randrange(1,4)):
                x = rng.randint(1,u)
                cost = rng.choice((0,1,5,8,10,19,200)) if mode!=2 else Q(rng.randrange(77),13)
                table[x] = min(table[x],cost)
            if mode==1 and rng.randrange(2)==0:
                table[u] = min(table[u],rng.randrange(3))
            for s in range(1,u):
                for c in cuts:
                    table[s&~c] = min(table[s&~c],table[s])
            for x in range(1,u+1):
                for y in range(1,x):
                    table[x|y] = min(table[x|y],table[x]+table[y])
        rows.append(table[:])
    return rows


def screen_test(rng,count):
    ans = Counter()
    for i in range(count):
        n = rng.randrange(1,180)
        limit = rng.randrange(20) if i%2 else 0
        scale = 1 << rng.randrange(0,100)
        values = [rng.randrange(1,10000)*scale for _ in range(n)]
        if i%3==0:
            values = [scale*(10000-j) for j in range(n)]
        if i%4==0:
            values[:n//2] = [rng.randint(0,30) for _ in range(n//2)]
        loads = sorted(values,reverse=True)
        prices = sorted([rng.randrange(1,12000)*scale for _ in range(n)], reverse=True)
        if i%5==0:
            prices = [max(1, (v*2+rng.randrange(-5,6))//5) for v in loads]
            prices.sort(reverse=True)
        queries = []
        def quote(j):
            queries.append(j)
            return prices[j]
        hit = screen(loads,quote,limit)
        assert len(set(queries))==len(queries)
        if hit:
            j,p = hit
            assert p==prices[j] and 5*p<2*loads[j]
            loads = [max(w-loads[j],0) for w in loads]
            ans["screen_hits"] += 1
        assert all(w<=limit or 128*w<=325*p for w,p in zip(loads,prices))
        ans["screen_cases"] += 1
        ans["screen_queries"] += len(queries)
    return ans


class Inspect(Suffix12):
    """Keep ghosts and exact issue and retirement cuts for offline audit."""
    def __init__(self, rows, approx=False):
        super().__init__(skip=False,audit=True,approximate=approx)
        self.rows = rows
        self.batches = []
        self.arrivals = []
        self.issues = {}
        self.charges = []
        self.snapshot = {}
        self.hold = 0
        self.qrows = [[0]+[int(x*64*self.scale)+self.scale for x in row[1:]] for row in rows]

    def _activate(self,duty,witness,mass,surface,start,files):
        at = len(files)
        end = super()._activate(duty,witness,mass,surface,start,files)
        p = files[at].parts[0]
        self.issues[p] = (self.t,start)
        assert self.rows[self.t][self.expand(witness)] * 64*self.scale <= p.mass
        return end

    def _screen(self,cost):
        super()._screen(cost)
        active = {p for pool in self.pools for f in pool.files
                  for p in f.parts if p.duty and p.due>=0}
        self.snapshot[self.t] = active
        for j in range(self.m-1):
            load = sum(p.mass for p in active if not p.duty & ((1<<j)-1))
            price = self.qrows[self.t][union(self.arrivals[j:-1])]
            assert 128*load<=325*price or load*64*self.m*(self.m+1)<=self.stats.births

    def _fire(self,pool,stop):
        for f in pool.targets:
            for p in f.parts:
                if p.due>=0 and p.duty:
                    t0,lo = self.issues[p]
                    assert lo + 9*p.mass == p.due <= pool.wake, (lo,p,pool,self.rows)
                    self.charges.append((t0,self.t,lo,p))
        super()._fire(pool,stop)

    def expand(self,mask):
        return union(self.arrivals[b.bit_length()-1] for b in members(mask))


def state(policy):
    def file(f):
        return f.surface,f.mass,f.due,tuple((a.duty,a.witness,a.mass,a.due) for a in f.parts)
    return sorted((p.end,p.wake,tuple(map(file,p.files)),tuple(map(file,p.targets)),
                   file(p.extra) if p.extra else ()) for p in policy.pools)


def certify(a,source,result,cnt):
    """Audit old-material, rent and purchase charges against arbitrary covers."""
    original=evaluate(a.rows,source)
    rounded=evaluate(a.qrows,source)
    B,R=rounded.build,rounded.read
    assert B<=(original.build*64+R)*a.scale and a.stats.births<=B
    cmp = convert(a.batches,[frozenset(c) for c in source])
    rows = cmp.history
    assert sum(map(len,rows))<=R
    oldpay = {}
    read = defaultdict(list)
    rewrites = defaultdict(list)
    starts = {}
    for t,t1,s in occurrences(rows):
        oldpay[t] = s ^ a.batches[t]
        assert not a.batches[t]&~s
        for v in range(t,t1+1):
            starts[v,s] = t
    assert sum(a.qrows[t][s] for t,s in oldpay.items())<=B
    for t0,t1,lo,p in a.charges:
        content = a.expand(p.duty)
        first = content&-content
        change = next((t for t in range(t0+1,t1+1) if oldpay.get(t,0)&first),None)
        if change is None:
            s, = [s for s in rows[t0] if s&first]
            assert starts[t1,s]==starts[t0,s]
            read[starts[t0,s],s].append((lo,p.due))
            cnt["service_payments"]+=1
        else:
            assert not content&~oldpay[change] and p in a.snapshot[change]
            rewrites[change].append(p)
            cnt["old_payments"]+=1
    totalrent = 0
    for spans in read.values():
        spans.sort()
        assert all(x[1]<=y[0] for x,y in zip(spans,spans[1:]))
        totalrent += sum(x[1]-x[0] for x in spans)
    assert totalrent<=R*3072*a.scale
    totalbuy = 0
    for t,ps in rewrites.items():
        f = sum(p.mass for p in ps)
        assert 128*f <= 325*a.qrows[t][oldpay[t]] or 64*f<=a.stats.births
        totalbuy+=f
    st=a.stats
    assert 128*totalbuy <= 325*B+2*st.births
    assert 9*st.active<=9*(st.births+st.packets+totalbuy)+totalrent
    assert 64*192*a.scale*result.cost<=192*st.births+425*st.active+473*st.packets
    assert 4718592*result.cost <= 883741*64*original.build + 56589341*R
    assert result.cost<=12*original.cost
    cnt["comparators"]+=1


def verify(rows,rng,cnt,exact=False,approx=False):
    check_rows(rows)
    a = Inspect(rows,approx)
    b = Suffix12(audit=True,approximate=approx)
    path = []
    prev = 1
    ends = [1]
    for t,row in enumerate(rows):
        mask = len(row)-prev
        a.batches.append(mask)
        if mask:
            a.arrivals.append(mask)
            ends.append(len(row))
        def quote(i,j):
            return row[ends[j]-ends[i]]
        if approx:
            errors = {}
            def report(i,j):
                v = 128*quote(i,j)
                if (i,j) not in errors:
                    errors[i,j] = rng.choice((max(0,-int(-(v-1)//1)), int(v+1)))
                z = errors[i,j]
                assert abs(z-v)<=1
                return z
            x = a.advance_observed(bool(mask),report)
            y = b.advance_observed(bool(mask),report)
            cnt["approx_observations"]+=len(errors)
        else:
            x = a.advance(bool(mask),quote)
            y = b.advance_floor(bool(mask),lambda i,j:int(64*quote(i,j)))
        assert x==y and state(a)==state(b)
        path.append(tuple(map(a.expand,x)))
        prev = len(row)
        cnt["frames"]+=1
        cnt["zero_rows"]+=int(0 in row[1:])
        cnt["r2_exceptions"]+=int(any(row[-1] < row[(len(row)-1)&~(p-1)] for p in ends))
    original=evaluate(rows,path)
    if not approx:
        assert original==from_tables(rows)
    else:
        cnt["approx_traces"]+=1
    for k,v in asdict(a.stats).items():
        if k in ("max_calls","peak_files"):
            cnt[k] = max(v,cnt[k])
        elif k not in ("active","handed","births","packets","skipped"):
            cnt[k] += v
    cnt["skipped"]+=b.stats.skipped
    cnt["cases"]+=1
    for c in backup_sources(a,rng):
        certify(a,c,original,cnt)
    if exact:
        opt = set_dp(rows)
        aux = rectangle_dp(rows)
        assert opt.cost==aux.cost<=original.cost
        for x in (opt,aux):
            certify(a,x.covers,original,cnt)
        cnt["exact"]+=1
        return ratio(original.cost,opt.cost)
    return Q(0)


def sparse(n,rng):
    """Growing m without constructing dense price rows. Whole intervals only."""
    results = []
    for mode in ("sum","cap","obsolescence","full_discount","balanced"):
        a = Suffix12(audit=True)
        prefix = [0]
        calls = set()
        total = 0
        for step in range(n):
            value = (n-step)*640 if mode=="balanced" else rng.choice((0,17,7000,64000,1<<24))
            prefix.append(prefix[-1]+value)
            def quote(i,j):
                nonlocal total
                assert (step,i,j) not in calls
                calls.add((step,i,j))
                total+=1
                v = prefix[j]-prefix[i]
                if mode=="cap":
                    return min(v,32000)
                if mode=="obsolescence":
                    return prefix[j]-prefix[max(i,min(j,step-7))]
                if mode=="full_discount":
                    # A former zero-cost universe forces its old suffixes
                    # to be zero. Only the last item need retain its cost.
                    return (value if j==step+1 and i>0 else 0)
                return v
            validate(a.advance_floor(True,quote),(1<<(step+1))-1)
            assert a.stats.calls==total
        for _ in range(3):
            a.advance_floor(False)
        assert a.stats.calls==total
        results.append(dict(mode=mode,m=n,calls=total,max_calls=a.stats.max_calls,
                            cancellations=a.stats.cancellations,doubled=a.stats.doubled,
                            peak_files=a.stats.peak_files,overwritten=a.stats.overwritten))
    return results


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parser=argparse.ArgumentParser()
    parser.add_argument("--seed",type=int,default=19497)
    parser.add_argument("--small",type=int,default=180)
    parser.add_argument("--large",type=int,default=220)
    parser.add_argument("--buckets",type=int,default=4000)
    parser.add_argument("--sparse",type=int,default=256)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    rng = Random(args.seed)
    cnt = screen_test(rng,args.buckets)
    worst,example=Q(0),None
    family=[[],[[0]],[[0,1],[0,1,11,0]],[[0,80],[0,80,40,120],[0,80,40,1]]]
    for x,y,z in product((0,1,2,7),repeat=3):
        family.append([[0,x], [0,x,y,min(z,x+y)]])
    family.extend(deals(rng,4 if i%70==0 else 3,4+i%2,i%3) for i in range(args.small))
    for j,rows in enumerate(family):
        r=verify(rows,rng,cnt,True,approx=(j%4==1))
        if r>worst:
            worst,example=r,rows
    for i in range(args.large):
        n=rng.randint(4,7)
        rows=deals(rng,n,rng.randint(n,2*n+2),i%3)
        verify(rows,rng,cnt,approx=(i%4==1))
    # The second atom and then both old atoms drop while the same pool
    # owns the detached package. This forces replacement before its wake.
    special = [[80],[80,100],[80,0,5],[0,0,5,30]]
    rows = [[sum(v for i,v in enumerate(parts) if x>>i&1)
             for x in range(1<<len(parts))] for parts in special]
    for mode in (False,True):
        verify(rows+rows[-1:]*27,rng,cnt,approx=mode)
    verify([[0,1], [0,1,1,2]]+[[0,1,1,2,2,3,3,4]]*2,rng,cnt)
    assert cnt["overwritten"] and cnt["doubled"] and cnt["approx_observations"]
    large=sparse(args.sparse,rng)
    assert cnt["r2_exceptions"] and cnt["skipped"] and cnt["cancellations"]
    result = dict(seed=args.seed,small=args.small,large=args.large,buckets=args.buckets,
                  counts=cnt,largest_tested_ratio=str(worst),witness=example,sparse=large,
                  scope="Finite checks. Exact frame OPT for the small cases only.")
    log=json.dumps(result,indent=2,default=str)
    print(log)
    if args.out:
        args.out.write_text(log+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
