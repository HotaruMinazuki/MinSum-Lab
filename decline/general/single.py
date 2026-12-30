"""Deterministic single-file renewal with a choice at the first skipped file.

Reference implementation. This is an event log for proof auditing. The
unbounded log is unnecessary if only the current cover is desired.
"""
from fractions import Fraction as Q

if __package__:
    from .old_screen import Old
    from .audit import union,bits
else:
    from old_screen import Old
    from audit import union,bits
from sim.general import Atom,File,Pool,envelope


class Single(Old):
    alpha=Q(4,21)
    h=Q(2,7)
    kappa=Q(17,7)
    epsilon=Q(1,256)
    cap=Q(1257,98)
    single=True

    def __init__(self):
        super().__init__()
        self.rawrows=[]
        self.rawbuild=Q()
        self.plans={}
        self.retired_empty=Q()
        self.V0=Q()
        self.closed=Q()
        self.closed_time=Q()
        self.idle=Q()
        self.idle_intervals=[]

    def state(self,universe,*,stable):
        seen=self.zero
        for p in self.pools:
            s,when,a,target=self.plans[p.owner.uid]
            assert s<=self.now<=when<=p.end
            assert target in p.files
            assert p.end-when<=2*self.h*target.mass and a<=target.mass
            if stable:
                assert when>self.now
                assert any(p.owner in f.atoms for f in p.files)
                assert sum(f.end<=self.now for f in p.files)<=2
            for f in p.files:
                assert not f.duty&seen
                seen|=f.duty
                assert f.end<=p.end
                assert self.c[f.duty]<=f.mass
                assert not f.duty&~f.main and self.real_carrier[f.uid]==f.main
                for b in bits(f.duty):
                    assert self.fences[b]<=p.end
        assert seen==universe
        assert self.retired+sum(f.mass for f in self.files())==self.W+self.P
        assert self.prefix_sum+2*self.master<=self.alpha*self.W/self.h+self.retired

    def plan(self,p):
        # Any independent packet is now a normal mature file, even on a
        # zero-duty reset. The owner may be gone only if the clock is due now.
        uid=p.owner.uid
        assert uid not in self.plans
        self.sat.pop(uid,None)
        files=p.files
        files.sort(key=lambda f:(f.end,f.uid))
        s,e=self.now,p.end
        assert files and e>=s
        a=Q()
        i=0
        while i<len(files):
            f=files[i]
            if self.h*(a+f.mass)>=e-max(s,f.end):
                break
            a+=f.mass
            i+=1
        assert i<len(files)
        b=files[i]
        cut=max(s,b.end)
        assert e-cut<=self.h*(a+b.mass)
        self.prefix_sum+=a
        if i>=2:
            take=files[:i]
            old=self.paid
            merged=self.make_file([x for f in take for x in f.atoms],
                                  [z for f in take for z in f.bundles])
            assert merged.mass==a and self.paid-old<=a
            self.fee+=self.paid-old
            files[:i]=[merged]
            self.stats['packs']+=1
        if i and e-self.h*a<=cut:
            when=e-self.h*a
            target=files[0]
            self.stats['prefix_alarm']+=1
        else:
            when=cut
            target=files[0] if i and a>=b.mass else b
            if i and target is b:
                self.stats['next_heavier']+=1
            if i and target is not b:
                self.stats['prefix_heavier']+=1
            if e-when>self.h*target.mass:
                self.stats['both_small']+=1
        if when==s:
            self.stats['immediate']+=1
        assert s<=when<=e and target.end<=when<=e-self.h*a
        assert a<=target.mass and e-when<=2*self.h*target.mass
        self.plans[uid]=(s,when,a,target)

    def close(self,p,trigger):
        s,when,a,take=self.plans.pop(p.owner.uid)
        length=self.now-s
        v=p.end-self.now
        assert self.now<=when and a+2*length<=(p.end-s)/self.h
        if trigger:
            assert self.now==when and take.end<=self.now
            assert a+2*length+v/self.h <= (p.end-s)/self.h+take.mass
        self.closed+=a+2*length
        self.closed_time+=length
        self.sat.pop(p.owner.uid,None)
        return take

    def activate(self,x,start,carrier=None):
        # An old carrier is immutable and can include obsolete records.
        assert x and self.c[x]>0
        w=self.c[x]
        v=start-self.now
        self.V+=v
        self.W+=w
        end=start+self.alpha*w
        atom=Atom(len(self.atoms),x,self.t,self.now,v,w,end,x&-x)
        for b in bits(x):
            assert self.fences.get(b,0)<=start
            assert self.clock.get(b,0)<=start
            self.clock[b]=end
        for b in bits(self.u):
            self.fences[b]=max(self.fences.get(b,0),end)
        self.atoms.append(atom)
        if carrier is None:
            assert v==0 and x==self.batches[-1]
            main=self.make_file([atom],[])
        else:
            self.files_created+=1
            main=File(self.files_created,[atom],[],carrier)
            assert not x&~carrier
            self.real_carrier[main.uid]=carrier
            self.stats['reuses']+=1
        new=Pool(atom,[main])
        rest=[]
        for p in self.pools:
            if p.end<=end:
                if p.owner.uid in self.plans:
                    self.close(p,False)
                new.files.extend(p.files)
            else:
                rest.append(p)
        self.pools=rest+[new]
        self.plan(new)

    def renew(self,p):
        self.events+=1
        f=self.close(p,True)
        p.files.remove(f)
        self.retired+=f.mass
        horizon=p.end
        v=horizon-self.now
        if v:
            self.stats['early']+=1
        for a in f.atoms:
            assert a.end<=self.now and a.retire is None
            a.retire=self.t
            a.event=self.events
        if f.duty:
            self.activate(f.duty,horizon,f.main)
        else:
            self.stats['ghost']+=1
            self.retired_empty+=f.mass
            self.V0+=v
            if p.files:
                if not any(p.owner in h.atoms for h in p.files):
                    assert not v
                    self.stats['ownerless']+=1
                self.plan(p)
            else:
                assert not v
                self.pools.remove(p)

    def check_bounds(self):
        K=sum(a.mass for a in self.atoms if a.canceled)
        assert self.kappa*self.P<=K<=self.B0+self.P
        assert self.retired<=self.W+self.P
        assert self.V<=2*self.h*(self.retired-self.retired_empty)
        assert self.V0<=2*self.h*self.retired_empty
        assert self.V+self.V0<=2*self.h*(self.W+self.P)
        assert self.prefix_sum+2*self.master==self.closed+sum(
            a+2*(self.now-s) for s,_,a,target in self.plans.values())
        assert self.prefix_sum+2*self.master<=self.alpha*self.W/self.h+self.retired
        assert self.extra<=self.paid<=self.B0+self.P+self.fee
        assert self.fee<=self.prefix_sum
        assert self.virtual<=self.areas+2*self.master
        assert self.areas<=self.V+self.alpha*self.W
        assert self.rawbuild<=self.extra
        A=1+2*self.h+self.alpha/self.h+self.alpha
        assert self.paid+self.virtual<=self.B0+A*self.W+(2+2*self.h)*self.P

    def advance(self,prices):
        prior=self.rawrows[-1] if self.rawrows else ()
        raw,c,self.real=envelope(prices,prior,self.check)
        self.rawrows.append(raw)
        self.w=(Q(),)+tuple(x+self.epsilon for x in raw[1:])
        self.c=(Q(),)+tuple(x+self.epsilon for x in c[1:])
        self.rows.append(self.w)
        self.crows.append(self.c)
        self.t+=1
        assert self.now==self.t
        old,self.u=self.u,len(raw)-1
        batch=old^self.u
        self.B0+=self.c[batch]
        self.batches.append(batch)
        pending=self.screen()
        assert pending==batch
        if batch:
            self.events+=1
            if self.c[batch]:
                self.activate(batch,self.now)
            else:
                self.park(batch)
        self.transitions.append((self.t,self.now,len(self.files())+bool(self.zero),None))
        while self.now<self.t+1:
            nextpool=min(self.pools,key=lambda p:(self.plans[p.owner.uid][1],p.owner.uid),default=None)
            due=self.plans[nextpool.owner.uid][1] if nextpool else Q(self.t+1)
            if due==self.now:
                count=len(self.files())+bool(self.zero)
                self.renew(nextpool)
                assert len(self.files())+bool(self.zero)<=count
                self.transitions.append((self.t,self.now,len(self.files())+bool(self.zero),None))
                self.state(self.u,stable=False)
                continue
            self.state(self.u,stable=True)
            files=self.files()
            stop=min([due,Q(self.t+1)]+[f.end for f in files if f.end>self.now])
            assert stop>self.now
            dt=stop-self.now
            self.master+=dt*len(self.pools)
            self.virtual+=dt*(len(files)+bool(self.zero))
            if self.zero and not self.pools:
                self.idle+=dt
                self.idle_intervals.append((self.t,self.now,stop,self.zero&-self.zero))
            self.areas+=sum(max(0,min(a.end,stop)-self.now) for f in files for a in f.atoms)
            self.now=stop
        out={f.main for f in self.files() if f.main}
        if self.zero:
            assert self.w[self.archive]==0 and not self.zero&~self.archive
            out.add(self.archive)
        assert union(out)==self.u
        prev=self.actual[-1] if self.actual else set()
        self.extra+=sum(self.w[x] for x in out-prev)
        self.rawbuild+=sum(raw[x] for x in out-prev)
        self.actual.append(out)
        self.end_counts.append((len(self.files())+bool(self.zero),None))
        self.check_bounds()
        return tuple(sorted(out))


def bound(cls=Single):
    k,a,h=cls.kappa,cls.alpha,cls.h
    A=1+2*h+a/h+a
    D=2+2*h
    buy=1+(1+k)*A+(A+D)/(k-1)
    rent=A/a
    print('A, D, buy, rent, smoothed rent', A,D,buy,rent,rent+cls.epsilon*buy)
    assert buy==cls.cap and rent+cls.epsilon*buy<=buy


if __name__=='__main__':
    bound()
