"""Experimental policy for local-only compaction. No theorem for arbitrary depth.

Activation of an already activated item x first checks whether all files which
coexisted in x's pool on its last issuance are now in the committed union.
An unresolved local winner joins the carrier as dormant material. It receives
neither new service nor another dual charge. One unresolved carrier is possible
only if the old event is early.
"""
from __future__ import annotations
from collections import Counter
from pathlib import Path
from fractions import Fraction as Q
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from credit.local_lsm import File, Pool, members, price, winners, union


class Freeze:
    def __init__(self,narrow=True):
        self.groups=[]
        self.keys=[]
        self.values=[]
        self.need=[]
        self.cut=[]
        self.narrow=narrow
        self.repeats=[]
        self.seen_bad=set()
        self.archive=0
        self.W=self.M=self.D=self.paid=self.first=self.bad=0
        self.history=[]
        self.events=0

    def event(self,s,batch):
        release=batch
        old=[]
        others=[]
        carried=nominal=retired=0
        start=s
        for p in self.groups:
            assert p.due>=s
            if p.due>s:
                old.append(p)
                continue
            release|=p.head
            retired+=p.p
            for f in p.other:
                if f.end<=s:
                    release|=f.ids
                    retired+=f.nominal
                else:
                    others.append(f)
            if p.end==s:
                release|=p.base
                retired+=p.g
            else:
                start=max(start,p.end)
                carried|=p.base
                nominal+=p.g
        assert nominal<=retired and release
        must=release|carried|self.archive
        # Decisions see only committed files and the historical file ids.
        local=winners(must,self.keys) & release
        hot=cold=0
        for i in members(local):
            if self.values[i]==0:
                continue
            if self.need[i] & ~must:
                cold|=1<<i
                self.repeats[i]+=1
            else:
                hot|=1<<i
                self.repeats[i]=0
        w=price(hot,self.values)
        d=price(cold,self.values)
        assert not d or nominal>0
        end=start+w
        g=nominal+w+d
        assert not g or end>s
        kept=[]
        if not g:
            assert not others
            self.archive=must
            self.groups=old
            actual=must
            total=head=0
        else:
            self.archive=0
            for p in old:
                if p.end<=end:
                    others.extend((p.main,*p.other))
                else:
                    kept.append(p)
            others.sort(key=lambda f:(f.end,f.ids&-f.ids))
            head=total=k=0
            while k<len(others) and total+others[k].nominal<g:
                total+=others[k].nominal
                head|=others[k].ids
                k+=1
            self.groups=kept+[Pool(must,g,head,total,end,tuple(others[k:]))]
            actual=must|head
            # Only the rest of the current pool can contain an old shadow.
            unresolved=union(f.ids for f in others[k:])
            for i in members(hot):
                # To witness a second stale reuse the missing successor
                # must have arisen between the two previous positive issues.
                self.need[i]=unresolved & ~((1<<self.cut[i])-1) if self.narrow else unresolved
                self.cut[i]=len(self.keys)
        # Global information below is for independent diagnostics only.
        global_latest=winners((1<<len(self.keys))-1,self.keys)
        stale=hot & ~global_latest
        for i in members(stale):
            assert i not in self.seen_bad
            self.seen_bad.add(i)
        self.bad+=price(stale,self.values)
        build=price(winners(actual,self.keys),self.values)
        assert build<=2*g
        self.paid+=build
        self.W+=w
        self.D+=d
        self.M+=retired
        self.history.append((s,batch,nominal,retired,hot,cold,head,w,d,
                             max(self.repeats,default=0),build))
        self.events+=1
        assert self.M+sum(p.g+p.p+sum(f.nominal for f in p.other) for p in self.groups)==self.W+self.D
        assert self.bad<=self.first
        assert self.paid<=4*(self.W+self.D)

    def run(self,arrivals,until=None):
        last=0
        for t,key,weight in arrivals:
            assert t>=last
            while self.groups and min(p.due for p in self.groups)<t:
                self.event(min(p.due for p in self.groups),0)
            batch=1<<len(self.keys)
            self.keys.append(key)
            self.values.append(weight)
            self.need.append(0)
            self.cut.append(len(self.keys))
            self.repeats.append(0)
            self.first+=weight
            last=t+1
            self.event(t,batch)
        while until and self.groups and min(p.due for p in self.groups)<until:
            self.event(min(p.due for p in self.groups),0)
        return self


def stats(xs):
    run=Freeze().run(xs,xs[-1][0]+1)
    return (float(run.D/max(run.W,1)),max(h[-2] for h in run.history),
            sum(bool(h[5]) for h in run.history),run.events)


def main():
    rng=Random(187)
    peak=(0,0,0,0)
    example=()
    length=0
    for step in range(350):
        t=0
        xs=[]
        for i in range(20):
            xs.append((t,rng.randrange(9),rng.randrange(3,91)))
            t+=rng.randrange(1,16)
        p=stats(xs)
        length+=p[3]
        if p>peak:
            peak,example=p,xs
    print('Cases',350,'events',length, 'peak',peak)
    print('Example',example)
    for v in Freeze().run(example).history:
        if v[5]:
            print('Dormant',v)
    print('PASS')


if __name__=='__main__':
    main()
