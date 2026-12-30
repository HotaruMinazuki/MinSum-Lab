"""Frozen vs eagerly retired whole files, including adversarial hot keys."""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from random import Random

from .deadline import Deadline
from .model import KV,frames,run,score,union,validate,unpack
from .stream_lsm import SparseLSM
from .stream_lsm_audit import tracks
from .verify import verify_kv_reads


def check(trace,tally,sweep=False,oracle=False):
    old=run(trace,Deadline(),lift=True)
    c=SparseLSM(collect=True)
    slots={}
    path=[]
    prev=set()
    lower=read=0
    versions=[]
    peak=0
    for batch,f,frame in zip(trace,frames(trace),old.covers,strict=True):
        expected={s for s in frame if s&f.latest}
        before=len(versions)
        rows=unpack(batch)
        versions.extend(rows)
        out=c.tick(iter(rows))
        assert len(set(out.retired))==len(out.retired)
        assert set(out.retired)<=set(slots)
        births=set()
        for b in out.made:
            assert b.file not in slots
            assert set(b.sources)<=set(out.retired)
            covered=union(slots[s] for s in b.sources)
            if b.fresh:
                covered|=f.batch
            assert all(covered&(1<<i) and f.latest&(1<<i) for i in b.versions)
            image=union(f.history[i] for i in b.versions)
            assert f.weight(image)==b.weight and image in expected
            assert image not in births
            births.add(image)
            slots[b.file]=image
        for name in out.retired:
            del slots[name]
        assert births==set(frame)-prev
        assert set(slots.values())==expected and len(expected)==out.files==len(slots)
        validate(slots.values(),f.universe)
        path.append(tuple(slots.values()))
        assert out.build==sum(f.weight(x) for x in births)
        assert out.read==out.files<=f.latest.bit_count()
        assert all(v.file.name in slots for v in c._heads.values())
        assert all((slot.name is None)==(not slot.active) for slot in c._slots.values())
        if sweep:
            if rows:
                assert all(i>=before for i in range(len(versions)) if f.latest&(1<<i))
            lower+=f.global_weight(f.batch)+(1 if f.universe else 0)
            assert out.files==int(bool(f.universe))
        tally["saved_frames"]+=int(len(frame)>out.files)
        tally["steps"]+=1
        read+=out.read
        prev=set(frame)
        peak=max(peak,out.files)
    actual=score(trace,path)
    assert actual.build==old.build and actual.read==read<=old.read
    if oracle:
        from .exact import cover_dp
        opt=cover_dp(trace)
        assert actual.cost<=5*opt.cost
        if sweep:
            assert lower==opt.cost
        tally["full_cover_opt"]+=1
    if sweep:
        assert actual.cost==lower
        tally["all_heads_replaced"]+=1
    tally["key_checks"]+=verify_kv_reads(trace,path)
    tally["files_retired_on_last_overwrite"]+=c.stats.collected
    tally["traces"]+=1
    tally["base_read"]+=old.read
    tally["pruned_read"]+=read
    tally["max_files"]=max(tally["max_files"],peak)


def large(n,mode):
    a=SparseLSM()
    b=SparseLSM(collect=True)
    sa=sb=peak=high=build=0
    for i in range(n):
        key=i if mode=="append" else (0 if mode=="hot" else (i//8000*191+i%2039)%65537)
        obj=(KV.delete(key,1) if i%19==12 else
             KV(key,(i%37+1)*7,i+(10**8 if i%7 else 4),i%7))
        demand=0 if i%16 else 13
        x=a.tick(obj,reads=demand)
        y=b.tick(obj,reads=demand)
        assert x.made==y.made and x.build==y.build
        assert y.files<=x.files
        if mode=="hot":
            assert y.files==1
        if mode=="append":
            assert x.files==y.files
        sa+=x.read
        sb+=y.read
        build+=y.build
        peak=max(peak,x.files)
        high=max(high,y.files)
    return dict(mode=mode,steps=n,old_peak=peak,new_peak=high,old_read=sa,
                new_read=sb,unchanged_build=build,retired=b.stats.collected)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--random",type=int,default=600)
    p.add_argument("--depth",type=int,default=4)
    p.add_argument("--long",type=int,default=4000)
    p.add_argument("--seed",type=int,default=953918)
    p.add_argument("--out",type=Path)
    opt=p.parse_args()
    tally=Counter()
    rng=Random(opt.seed)
    alpha=(None,KV(0,0),KV(0,4,3,1),KV.delete(0),KV(1,2),KV(2,15))
    for trace in product(alpha,repeat=opt.depth):
        one=all(v is None or v.key==0 for v in trace)
        check(trace,tally,one,oracle=(opt.depth<=5 and sum(x is not None for x in trace)<=4))
    for trace in tracks(rng,opt.random):
        check(trace,tally)
    for _ in range(200):
        keycount=rng.randrange(1,15)
        rows=[None]
        for i in range(1,18):
            if rng.randrange(4)==0:
                rows.append(None)
            else:
                batch=[KV.delete(k,1) if rng.randrange(5)==0 else
                       KV(k,rng.randrange(30),i+rng.randrange(4),0)
                       for k in range(keycount)]
                rng.shuffle(batch)
                rows.append([KV(batch[-1].key,21)]+batch)
        check(rows,tally,True)
    report=dict(depth=opt.depth,random=opt.random,seed=opt.seed,counts=dict(tally),
        stress=[large(opt.long,m) for m in ("hot","append","rotating")],
        scope="Identical insertion stream and clock for each pair. No disk timing.")
    text=json.dumps(report,indent=2)
    print(text)
    if opt.out:
        opt.out.write_text(text+"\n",encoding="utf8")


if __name__=="__main__":
    main()
