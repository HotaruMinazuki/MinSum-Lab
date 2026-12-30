"""Adversarial probe for two separated, same-key physical versions."""
from __future__ import annotations

import random
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sim.deadline import Deadline


def run(masses, x, y, details=False):
    ds=Deadline(skip=False)
    stale=[]
    rows=[]
    mark=(1<<x) | (1<<y)
    def weight(ids):
        p=ids
        ans=0
        while p:
            item=p & -p; p ^=item
            ans += masses[item.bit_length()-1]
        if ids & mark == mark:
            ans -= masses[x]
        return ans
    def step(t,fresh):
        input_masks=list(ds.files)
        selected=[]
        def observe(mask):
            selected.append(mask)
            return weight(mask)
        ds._event(t, fresh, observe)
        sel=selected[0]
        assert len(selected)==1
        if details:
            out=','.join(''.join(chr(65+i) for i in range(len(masses)) if m>>i & 1) for m in ds.files)
            rel=''.join(chr(65+i) for i in range(len(masses)) if sel>>i & 1)
            print(t,rel,[(z.end,z.trigger(),z.base_mass) for z in ds.pools],out)
        merged=any(m & mark==mark for m in ds.files)
        if t>=y and not merged and sel>>x & 1:
            stale.append(t)
        return merged
    for t,w in enumerate(masses):
        if w and step(t,1<<t):
            return stale
        if not w and ds.pools and ds.pools[-1].due==t and step(t,0):
            return stale
    for _ in range(3*len(masses)):
        if not ds.pools:
            break
        if step(ds.pools[-1].due,0):
            break
    return stale


def minimize(masses,x,y,goal):
    changed=True
    while changed:
        changed=False
        for i,w in enumerate(masses):
            for nw in range(w):
                if not nw and i in (x,y):
                    continue
                m=masses[:i]+[nw]+masses[i+1:]
                if len(run(m,x,y))>=goal:
                    masses=m
                    changed=True
                    break
    return masses


def probe(seed=218, n=20000):
    rng=random.Random(seed)
    best=0
    for j in range(n):
        m=rng.randint(5,23)
        masses=[rng.choice([0,0,0,1,2,3,4,5,7,9,13,17,21,29]) for _ in range(m)]
        x,y=sorted(rng.sample(range(m),2))
        masses[x]=rng.randint(2,10)
        masses[y]=rng.randint(1,12)
        stale=run(masses,x,y)
        if len(stale)>best:
            best=len(stale)
            print(j,x,y,masses,stale,flush=True)
            reduced=minimize(masses,x,y,best)
            print('reduced',x,y,reduced,run(reduced,x,y),flush=True)
            run(reduced,x,y,True)
    print('best',best)

if __name__=='__main__':
    probe()
