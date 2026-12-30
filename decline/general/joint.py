"""Independent combination of joint input screening, per-pool satellites
and the permanently free archive. The baseline scheduler is sim.general.
"""
from __future__ import annotations
from fractions import Fraction as Q
if __package__:
    from . import audit
    from .audit import bits,union,Instrumented
else:
    import audit
    from audit import bits,union,Instrumented
from sim.general import General,File,envelope


class BundleFile(File):
    @property
    def end(self):
        return max((a.end for a in self.atoms),default=Q(0))


class Joint(Instrumented):
    birth_weight=Q(1)
    atomic_screen=False
    alpha=Q(5,28)
    h=Q(4,11)
    kappa=Q(14,5)
    cap=Q(12173,330)

    def __init__(self):
        super().__init__()
        self.joint=True
        self.multiplier=1
        self.sat={}
        self.reserve=[]

    def make_file(self,atoms,bundles):
        if atoms:
            return super().make_file(atoms,bundles)
        self.files_created+=1
        duty=union(s for s,_ in bundles)
        self.paid+=self.c[duty]
        assert self.c[duty]==self.c[duty|self.zero]
        self.real_carrier[self.files_created]=self.real[duty|self.zero]
        return BundleFile(self.files_created,[],bundles,self.real[duty])

    def indicator(self):
        if not self.growth:
            return None
        return None if any(a.uid>=self.growth[0] for f in self.files()
                           for a in f.atoms) else self.growth

    def subtotal(self,z):
        if self.atomic_screen:
            return sum((self.c[a.mask] for a in z),Q())
        return self.c[union(a.mask for a in z)]

    def screen(self):
        batch=fresh=self.batches[-1]
        q=self.c[batch]
        assert 1<=self.birth_weight<=self.kappa
        reserve=self.birth_weight*q
        for s in self.suffixes():
            price=self.c[s]
            choices=[(f,p,f.eligible(s)) for p in self.pools for f in p.files]
            choices=[(f,p,z) for f,p,z in choices if z]
            fee=sum(self.subtotal(z) for _,_,z in choices)
            if fee+self.birth_weight*q<=self.kappa*price:
                continue
            assert choices and q<=price
            _,p,_=max(choices,key=lambda v:(v[1].end,-v[0].uid))
            actors=[a for _,_,z in choices for a in z]
            x=union(a.mask for a in actors)|batch
            assert fee<=sum(a.mass for a in actors)
            if self.atomic_screen:
                reserve=self.kappa*q
                assert fee>(self.kappa-self.birth_weight)*q
            self.stats['canceled_atoms']+=len(actors)
            for a in actors:
                a.canceled=True
            for b in bits(x):
                assert self.fences.get(b,0)<=p.end
                self.fences[b]=p.end
            bundles=[(x,price)]
            prior=self.sat.get(p.owner.uid)
            if prior and prior in p.files:
                assert prior.start_suffix&~s==0
                bundles.extend(prior.bundles)
                p.files.remove(prior)
                self.stats['replaced']+=1
            host=self.make_file([],bundles)
            assert host.duty&~s==0 and self.c[host.duty]<=price
            host.start_suffix=s
            p.files.append(host)
            self.sat[p.owner.uid]=host
            self.P+=price
            self.Q+=q
            assert self.P*self.kappa<=self.W+self.birth_weight*self.Q
            fresh=0
            break
        files=self.files()
        self.reserve.append(reserve)
        for s in self.suffixes():
            assert reserve+sum(self.subtotal(f.eligible(s)) for f in files)<=self.kappa*self.c[s]
        self.snapshots.append({a.uid:f.uid for f in files for a in f.atoms if not a.canceled})
        self.state(self.u^fresh,stable=False)
        return fresh

    def stable(self):
        super().state(self.u,stable=False)
        for p in self.pools:
            assert not p.trigger(self.now,self.h)
            extra=self.sat.get(p.owner.uid)
            assert sum(f.end<=self.now for f in p.files if f is not extra)<=1
            for f in p.files:
                assert not f.duty&~self.real_carrier[f.uid]
                if self.growth and any(a.uid>=self.growth[0] for a in f.atoms):
                    assert not self.zero&~self.real_carrier[f.uid]

    def next_stop(self,files):
        return min([Q(self.t+1)]+[f.end for f in files if f.end>self.now])

    def check_bounds(self):
        assert self.extra<=self.paid<=(2+self.alpha/self.h)*self.W+2*self.P
        assert self.V/self.h+self.M0<=self.W+self.P
        assert self.master<=self.alpha*self.W
        assert self.areas<=self.V+self.alpha*self.W
        assert self.virtual<=self.areas+2*self.master

    def advance(self,prices):
        self.w,self.c,self.real=envelope(prices,self.w,self.check)
        self.rows.append(self.w)
        self.crows.append(self.c)
        self.t+=1
        old,self.u=self.u,len(self.w)-1
        batch=self.u^old
        self.B0+=self.c[batch]
        self.batches.append(batch)
        fresh=self.screen()
        self.transitions.append((self.t,self.now,len(self.files()),self.indicator()))
        while self.now<self.t+1:
            act=[p for p in self.pools if p.trigger(self.now,self.h)]
            if act or fresh:
                prior=len(self.files())
                prior_archive=bool(self.indicator())
                self.flush(act,fresh)
                assert len(self.files())<=prior+bool(fresh)
                assert len(self.files())+bool(self.indicator())<=prior+prior_archive+bool(fresh)
                fresh=0
                self.state(self.u,stable=False)
                continue
            self.stable()
            files=self.files()
            stop=self.next_stop(files)
            dt=stop-self.now
            self.master+=dt*len(self.pools)
            self.areas+=sum(max(0,min(a.end,stop)-self.now)
                            for f in files for a in f.atoms)
            self.virtual+=dt*len(files)
            self.now=stop
        files=self.files()
        flag=self.indicator()
        out={self.real_carrier[f.uid] for f in files}
        if flag:
            assert not self.w[self.archive] and not self.zero&~self.archive
            out.add(self.archive)
        out.discard(0)
        assert union(out)==self.u and len(out)<=len(files)+bool(flag)
        prev=self.actual[-1] if self.actual else set()
        self.extra+=sum(self.w[x] for x in out-prev)
        self.actual.append(out)
        self.end_counts.append((len(files),flag))
        self.check_bounds()
        return tuple(sorted(out))

    def trace(self):
        from sim.setopt import evaluate
        rows=getattr(self,'rawrows',self.rows)
        return evaluate(rows,[tuple(sorted(x)) for x in self.actual])


if __name__=='__main__':
    audit.CORE=Joint
    audit.main()
