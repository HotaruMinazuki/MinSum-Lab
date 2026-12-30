"""Lightest-first under proportional or bounded nonuniform decay, DECLINE §4.

All weighting and reset decisions use the current frame. Decisions can use a
custom reference, even one that produces overlapping logical components.
"""
from __future__ import annotations
from fractions import Fraction as Q
from pathlib import Path
import sys

if __name__=='__main__':
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]))

from decline.lightest.transfer import Price,ZERO,amount,coverage_tails,bits,union
from sim.deadline import Deadline


def scale(gamma,v):
    return Price(gamma*v.weight,v.copies)


class Drift:
    lift=False

    def __init__(self, *, reference=None, cap=None, audit=False):
        self.reference=Deadline() if reference is None else reference
        self.cap=cap
        if cap is not None and (isinstance(cap,float) or cap<1):
            raise ValueError('Use an exact cap of at least 1')
        self.audit=audit
        self.old={}
        self.prev=()
        self.gamma=self.peak=Q(1)
        self.reset=self.resets=self.build=self.read=0
        self.ref_build=self.ref_read=self.initial=self.steps=0

    def step(self,t,batch,cover,weight):
        self.steps+=1
        u=union(cover)|batch
        ref=tuple(self.reference.step(t,batch,self.prev,weight))
        assert union(ref)==u
        fresh=amount(batch,weight)
        bill=sum((amount(s,weight) for s in set(ref).difference(self.prev)),ZERO)
        assert bill>=fresh
        old=self.old
        self.old={bit:amount(bit,weight).weight for bit in bits(u)}
        if not all(0<=self.old[b]<=v for b,v in old.items()):
            raise ValueError("only nonincreasing additive inputs")
        ratios=[self.old[b]/v for b,v in old.items() if v]
        lo=min(ratios,default=1)
        hi=max(ratios,default=1)
        if not lo or self.cap is not None and self.gamma*hi>lo*self.cap:
            self.gamma=Q(1)
            self.resets+=1
            self.reset+=weight(u^batch)
            answer=(u,) if u else ()
        else:
            self.gamma=self.gamma*hi/lo
            self.peak=max(self.peak,self.gamma)
            cap=scale(self.gamma,bill-fresh)
            current=batch
            used=ZERO
            files=sorted((amount(s,weight),s) for s in cover)
            for p,s in files:
                if used+p>cap:
                    break
                used+=p
                current|=s
            answer=tuple(sorted([s for _,s in files if not current&s]+
                                ([current] if current else [])))
        self.prev=ref
        self.build+=sum(weight(s) for s in set(answer).difference(cover))
        self.read+=len(answer)
        self.ref_build+=bill.weight
        self.ref_read+=len(ref)
        self.initial+=fresh.weight
        assert self.build<=self.initial+self.peak*(self.ref_build-self.initial)+self.reset
        assert union(answer)==u and sum(x.bit_count() for x in answer)==u.bit_count()
        assert self.read<=2*self.ref_read
        if self.audit:
            base=coverage_tails(ref,u,weight)
            ordered=sorted(amount(x,weight) for x in answer)
            tails=[ZERO]
            for price in ordered:
                tails.append(tails[-1]+price)
            for k,value in enumerate(base):
                assert tails[max(0,len(answer)-2*k)]<=scale(self.gamma,value)
        return answer


def main():
    from sim.model import run,Decay
    from sim.exact import optimum
    from random import Random
    rng=Random(9027)
    cases=steps=resets=common=0
    peak=Q()
    for i in range(240):
        n=rng.randrange(3,9)
        uniform=not i%2
        choices=(Q(1),Q(1),Q(2,3),Q(1,2),Q(0))
        factors=[rng.choice(choices) for _ in range(n)]
        xs=[]
        count=0
        for j in range(n):
            if count>=4 or rng.random()<.33:
                xs.append(None)
                continue
            count+=1
            w=p=rng.randrange(9)
            drops=[]
            for r in range(j+1,n):
                f=factors[r] if uniform else rng.choice(choices)
                if f<1 and p:
                    p*=f
                    drops.append((r+1,p))
            xs.append(Decay(w,tuple(drops)))
        policy=Drift(audit=True,cap=3 if i%3 else None)
        trace=run(xs,policy,lift=False)
        exact=optimum(xs).cost
        assert trace.build==policy.build and trace.read==policy.read
        assert exact<=trace.cost<=(4*policy.peak+2)*exact+policy.reset
        if uniform:
            assert policy.reset==0 and policy.peak==1
            common+=1
        steps+=policy.steps
        cases+=1
        resets+=policy.resets
        if exact:
            peak=max(peak,Q(trace.cost)/exact)
    print('cases',cases,'common',common,'steps',steps,'resets',resets,'peak',peak)
    print('PASS')


if __name__=='__main__':
    main()
