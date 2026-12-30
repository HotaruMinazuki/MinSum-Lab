"""Reconstruct every frozen image from ordinal deltas; independent slow oracle."""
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
from .model import frames,KV,members,run,union,validate,unpack
from .scalar import Scalar
from .stream_lsm import SparseLSM
from .verify import verify_kv_reads


def tracks(rng,n):
    yield [None,None]
    yield [[KV("x",12),KV("x",2)],KV.delete("x"),None,None,KV(1,7,2,3)]
    yield [KV(0,10,3,0),KV(1,10),KV(2,1),None]*5
    yield [KV(0,0),KV(0,0,1),KV.delete(0,0),KV(0,2),None,KV.delete(0,1)]
    yield [KV(0,1),KV(0,1),KV(0,1),None,KV(0,2),None]
    yield [KV("a",Q(1,10**72),2,0),KV("b",3),None,KV("b",7,4,1)]
    yield [KV(2,11,t+1000,1) for t in range(43)]
    yield [KV(0,w) for w in (5,0,5,3,2)]+[None]  # empty output image
    yield [KV(3,7,2,1),KV(3,3,4,0),KV(3,4),None]
    for _ in range(n):
        wid=rng.choice((1,1,2,3,8,25,500000))
        trace=[]
        for i in range(1,1+rng.randint(2,32)):
            batch=[]
            for _ in range(rng.choice((0,0,0,1,1,1,2,2,5,9))):
                key=rng.randrange(wid)
                if rng.randrange(6)==0:
                    key=str(key)
                if rng.randrange(4)==0:
                    batch.append(KV.delete(key,rng.choice((0,1,2))))
                else:
                    w=rng.choice((0,0,1,Q(1,7),Q(9,2),2,3,5,13,60,10**23))
                    deadline=rng.choice((None,None,1,i,i+1,i+rng.randrange(2,10),i+10000))
                    z=rng.choice((0,min(w,1),w))
                    batch.append(KV(key,w,deadline,z,value=str(i)))
            trace.append(batch)
        yield trace


def check(trace,stats,rng=None):
    a=SparseLSM()
    slow=run(trace,Deadline(),lift=True) if rng is None else None
    slots={}
    previous={}
    allrows=[]
    paid=0
    covers=[]
    virtual=Scalar()
    history=[]
    handles=[]
    last={}
    images={}
    seen=set()
    for row,f in zip(trace,frames(trace),strict=True):
        items=unpack(row)
        history.extend(items)
        demand=1 if not rng else rng.choice((0,0,0,1,Q(1,10),Q(7,3),23,10**3))
        change=a.tick(iter(items),reads=demand)
        # A separate full-history projection also works with zero query demand.
        born=(f.batch&-f.batch).bit_length()-1 if f.batch else len(f.sizes)
        for i in range(born):
            price=f.global_weight(1<<i)
            if price!=allrows[i]:
                h=handles[i]
                virtual.decrease(h,h.price-(allrows[i]-price))
                allrows[i]=price
        ans=virtual.tick(f.global_weight(f.batch) if items else None,reads=demand)
        for i in range(born,len(f.sizes)):
            handles.append(ans.handle)
            allrows.append(f.global_weight(1<<i))
        for e in ans.output:
            mask=union(last.pop(i) for i in e.inputs)|(f.batch if e.fresh else 0)
            for i in e.inputs:
                del images[i]
            last[e.uid]=mask
            images[e.uid]=f.project(mask)
        expected=set(images.values())-{0}
        if slow is not None:
            assert set(slow.covers[f.t-1])==expected
        assert len(set(change.retired))==len(change.retired)
        assert set(change.retired)<=set(slots)
        available={i for i in range(born,len(f.sizes))}
        added=0
        for plan in change.made:
            assert plan.file not in seen
            seen.add(plan.file)
            assert plan.versions and all(i<len(history) for i in plan.versions)
            assert len(set(plan.versions))==len(plan.versions)
            assert set(plan.sources)<=set(change.retired)
            readable=set.union(available if plan.fresh else set(),
                               *(set(slots[k]) for k in plan.sources))
            for i in plan.versions:
                assert i in readable and (1<<i)&f.latest
            mask=union(f.history[i] for i in plan.versions)
            assert mask not in previous.values()
            assert plan.weight==f.weight(mask)
            added+=plan.weight
            slots[plan.file]=plan.versions
        for k in change.retired:
            slots.pop(k)
        now={k:union(f.history[i] for i in ids) for k,ids in slots.items()}
        validate(now.values(),f.universe)
        assert set(now.values())==expected and len(now)==change.files
        assert change.read==len(now)*demand
        assert added==change.build==sum(f.weight(x) for x in expected-set(previous.values()))
        previous=now
        paid+=change.cost
        covers.append(tuple(now.values()))
        assert len(a._alarms)<=2*len(a._heads)
        assert sum(len(slot.active) for slot in a._slots.values())==len(a._heads)
        assert len(a._heads)==f.latest.bit_count()
        for k,b in a._heads.items():
            assert b.file.active[b.pos]==k and history[b.index].key==k
            assert (1<<b.index)&f.latest and b.price==f.sizes[b.index]
            assert b.index in slots[b.file.name]
        stats["frames"]+=1
        stats["zero_query"]+=int(not demand)
        stats["nonunit_query"]+=int(demand!=1)
        stats["overlap_frames"]+=int(sum(x.bit_count() for x in expected)>f.universe.bit_count())
    if slow is not None:
        assert paid==slow.cost
    stats["keys_read"]+=verify_kv_reads(trace,covers)
    stats.update(asdict(a.stats))
    stats["traces"]+=1


def large(n,mode):
    # No complete history in the stress path.
    a=SparseLSM()
    high=peak=0
    for i in range(n):
        key = i if mode=="append" else (0 if mode=="hot" else (i//8000*191+i%2039)%65537)
        obj=(KV.delete(key,1) if i%19==12 else
             KV(key,(i%37+1)*7,i+(10**8 if i%7 else 4),i%7))
        out=a.tick(obj,reads=(0 if i%16 else 13))
        assert out.files>0 and len(a._alarms)<=2*len(a._heads)
        high=max(high,len(a._alarms))
        peak=max(peak,out.files)
    return dict(mode=mode,steps=n,physical_peak=peak,keys=len(a._heads),
                peak_alarms=high,virtual_peak=a.control.stats.peak_files,
                counts=asdict(a.stats))


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--random",type=int,default=400)
    p.add_argument("--depth",type=int,default=4)
    p.add_argument("--long",type=int,default=10000)
    p.add_argument("--seed",type=int,default=953918)
    p.add_argument("--out",type=Path)
    a=p.parse_args()
    count=Counter()
    rng=Random(a.seed)
    alpha=(None,KV(0,0),KV(0,4,3,1),KV.delete(0),KV(1,2),KV(2,15))
    for trace in product(alpha,repeat=a.depth):
        check(trace,count)
    for i,trace in enumerate(tracks(rng,a.random)):
        check(trace,count)
        if i%3==0:
            check(trace,count,rng)
    counts={}
    bad=SparseLSM()
    for v in (12,[1],[KV(0,3),object()]):
        try:
            bad.tick(v)
        except TypeError:
            assert bad.stats.versions==bad.files==bad.control.stats.steps==0
            counts["invalid_rejected"]=counts.get("invalid_rejected",0)+1
        else:
            raise AssertionError("accepted an invalid stream")
    if a.depth>=4:
        for k in ("reused","empty_images","overlap_frames","stale_timers","elapsed_markers","timer_rebuilds"):
            assert count[k]>0,k
    report=dict(seed=a.seed,depth=a.depth,random=a.random,counts=dict(count),**counts,
                stress=[large(a.long,m) for m in ("append","hot","rotating")],
                scope="Ordinal plans, no data transfer. Variable queries use full-image oracle.")
    text=json.dumps(report,indent=2)
    print(text)
    if a.out:
        a.out.write_text(text+"\n",encoding="utf8")


if __name__=="__main__":
    main()
