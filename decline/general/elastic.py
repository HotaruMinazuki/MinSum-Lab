"""Time-dependent pool thresholds. Deterministic <17.401 for General.

This module reuses only the baseline data types plus the independent joint
screen/zero-set controller in joint.py. Every arm of the proof is checked
with exact rational arithmetic. Epochs are restarted also on a free flush.
"""
from __future__ import annotations
from fractions import Fraction as Q
if __package__:
    from . import audit
    from .audit import union,bits
    from .joint import Joint
else:
    import audit
    from audit import union,bits
    from joint import Joint
from sim.general import Atom,Pool


class TimedPool(Pool):
    def finished_mass(self,now):
        return sum(f.mass for f in self.files if f.end<=now)

    def trigger(self,now,h):
        return self.end-now<=h*self.finished_mass(now)


class Elastic(Joint):
    alpha=Q(17279,100000)
    h=Q(961,2500)
    kappa=Q(1947,1000)
    cap=Q(17401,1000)
    strong=True

    def __init__(self):
        super().__init__()
        self.epochs={}
        self.budget=self.prefix_sum=self.fee=Q()

    def pack(self,p):
        s=self.now
        assert not p.trigger(s,self.h)
        p.files.sort(key=lambda f:(f.end,f.uid))
        m=Q()
        k=0
        T=(p.end-s)/self.h
        for f in p.files:
            if self.h*(m+f.mass)>=p.end-max(s,f.end):
                break
            m+=f.mass
            k+=1
        assert k<len(p.files) and p.files[k].end>s
        assert max([s]+[f.end for f in p.files[:k]])<=p.end-self.h*m
        assert p.owner.uid not in self.epochs
        self.epochs[p.owner.uid]=(s,T,m)
        self.budget+=T
        self.prefix_sum+=m
        if k>=2:
            take=p.files[:k]
            before=self.paid
            new=self.make_file([a for f in take for a in f.atoms],
                               [b for f in take for b in f.bundles])
            self.fee+=self.paid-before
            assert new.mass==m and self.paid-before<=m
            p.files[:k]=[new]
            self.stats['packs']+=1
        elif k==0:
            self.stats['empty_packs']+=1

    def close(self,p):
        record=self.epochs.pop(p.owner.uid,None)
        if record is not None:
            s,T,m=record
            assert m+2*(self.now-s)<=T
            assert m+(self.now-s)/self.h<=T

    def flush(self,triggered,fresh):
        start=self.now
        self.events+=1
        old_zero=self.zero
        retired=[]
        for p in triggered:
            self.close(p)
            if p.end>self.now:
                self.stats['early']+=1
                if p.end-self.now< p.owner.life:
                    self.stats['partial_life']+=1
            due=[f for f in p.files if f.end<=self.now]
            assert due and p.end-self.now<=self.h*sum(f.mass for f in due)
            retired.extend(due)
            p.files=[f for f in p.files if f.end>self.now]
            if p.files:
                start=max(start,p.end)
            else:
                self.pools.remove(p)
        m=sum(f.mass for f in retired)
        self.retired+=m
        for f in retired:
            for old in f.atoms:
                assert old.retire is None and old.end<=self.now
                old.retire=self.t
                old.event=self.events
        x=union(f.duty for f in retired)|fresh
        w=self.c[x]
        v=start-self.now
        assert (retired or fresh) and v<=self.h*m
        if w==0:
            self.M0+=m
            self.zero|=x
            assert self.c[self.zero]==0
            if old_zero!=self.zero:
                new=old_zero^self.zero
                self.archive=self.real[self.zero]
                self.growth=(len(self.atoms),new&-new,start)
            for p in triggered:
                if p.files:
                    self.pack(p)
                    self.stats['zero_repack']+=1
        else:
            self.W+=w
            self.V+=v
            end=start+self.alpha*w
            a=Atom(len(self.atoms),x,self.t,self.now,v,w,end,x&-x)
            for b in bits(x):
                assert self.fences.get(b,0)<=start
                assert self.clock.get(b,0)<=start
                self.clock[b]=end
            for b in bits(self.u^self.zero):
                self.fences[b]=max(self.fences.get(b,0),end)
            self.atoms.append(a)
            files=[self.make_file([a],[])]
            keep=[]
            for p in self.pools:
                if p.end<=end:
                    self.close(p)
                    files.extend(p.files)
                else:
                    keep.append(p)
            p=TimedPool(a,files)
            self.pools=keep+[p]
            if not p.trigger(self.now,self.h):
                self.pack(p)
            else:
                self.stats['immediate']+=1
        self.transitions.append((self.t,self.now,len(self.files()),self.indicator()))

    def next_stop(self,files):
        upper=super().next_stop(files)
        stop=min([upper]+[p.end-self.h*p.finished_mass(self.now) for p in self.pools])
        assert stop>self.now
        if stop<upper:
            self.stats['advanced_trigger']+=1
        return stop

    def check_bounds(self):
        for s,T,m in self.epochs.values():
            assert m+(self.now-s)/self.h<=T
        assert self.extra<=self.paid<=self.W+self.P+self.fee
        assert self.V/self.h+self.M0<=self.W+self.P
        assert self.budget<=(self.V+self.alpha*self.W)/self.h+self.M0
        assert self.fee<=self.prefix_sum
        assert self.areas<=self.V+self.alpha*self.W
        assert self.virtual<=self.areas+2*self.master
        assert self.prefix_sum+2*self.master<=self.budget
        assert self.paid+self.virtual<=self.W+self.P+self.areas+self.budget
        K=sum(a.mass for a in self.atoms if a.canceled)
        assert self.kappa*self.P<=K+self.birth_weight*self.Q
        assert K+self.Q<=self.B0+self.P
        assert self.P*(self.kappa-1)<=self.B0+(self.birth_weight-1)*self.Q


if __name__=='__main__':
    audit.CORE=Elastic
    audit.main()
