"""Exact periodic acceleration of the unperturbed deterministic algorithm.

The physical output is the same as Natural.advance. Only the current files,
pools and prices are retained. No service history is expanded during a skip.
"""
from collections import Counter
from fractions import Fraction as Q

if __package__:
    from .audit import union
    from .joint import BundleFile
    from .natural import Natural
else:
    from audit import union
    from joint import BundleFile
    from natural import Natural
from sim.general import Atom,File,Pool,envelope
from sim.model import Trace


class Fast(Natural):
    # Monitoring counters whose differences repeat on every invisible cycle.
    cyclic=('W','V','retired','matched','closed','closed_time','prefix_sum')

    def __init__(self,*,check=False,keep=False):
        super().__init__(check=check)
        self.keep=keep
        self.peak=self.count=self.width=0
        self.issued=0
        self.previous=set()
        self.explicit=0
        self.skipped=0
        self.jumps=0
        self.structural=0
        self.signatures=Counter()
        self.table_peak=0
        self.run=0
        self.longest=0
        self.guard=None

    def make_file(self,atoms,bundles):
        self.files_created+=1
        mask=union(a.mask for a in atoms if not a.canceled)|union(b for b,p in bundles)
        self.paid+=self.c[mask]
        out=BundleFile(self.files_created,atoms,bundles,self.real[mask])
        assert self.c[mask]<=out.mass
        return out

    def activate(self,x,start,carrier=None):
        w=self.c[x]
        v=start-self.now
        assert w>0 and v>=0
        end=start+self.alpha*w
        self.W+=w
        self.V+=v
        a=Atom(self.issued,x,self.t,self.now,v,w,end,x&-x)
        self.issued+=1
        if carrier is None:
            main=self.make_file([a],[])
        else:
            self.files_created+=1
            main=File(self.files_created,[a],[],carrier)
            assert not x&~carrier
        new=Pool(a,[main])
        left=[]
        for p in self.pools:
            if p.end<=end:
                if p.owner.uid in self.plans:
                    self.close(p,False)
                new.files.extend(p.files)
            else:
                left.append(p)
        self.pools=left+[new]
        self.plan(new)

    def screen_old(self):
        # Bucket by the oldest bit before scanning entire batches from right
        # to left. Each normal atom needs just one price evaluation.
        atoms=[]
        amounts=Counter()
        for p in self.pools:
            for f in p.files:
                for a in f.atoms:
                    if not a.canceled:
                        atoms.append((a,p))
                        amounts[a.oldest]+=self.c[a.mask]
        chosen=tail=0
        total=Q()
        for batch in reversed(self.batches):
            tail|=batch
            while batch:
                b=batch&-batch
                total+=amounts[b]
                batch^=b
            if total>self.kappa*self.c[tail]:
                chosen=tail
        if not chosen:
            return
        subset=[(a,p) for a,p in atoms if a.oldest&chosen]
        holder=max((p for a,p in subset),key=lambda p:p.end)
        x=union(a.mask for a,p in subset)
        for a,p in subset:
            a.canceled=True
        fee=self.c[chosen]
        entries=[(x,fee)]
        prior=self.sat.get(holder.owner.uid)
        if prior in holder.files:
            assert not prior.start_suffix&~chosen
            holder.files.remove(prior)
            entries+=prior.bundles
        f=self.make_file([],entries)
        f.start_suffix=chosen
        holder.files.append(f)
        self.sat[holder.owner.uid]=f
        self.P+=fee

    def fingerprint(self,p):
        # At most one file is older than the last k-1 positive renewals.
        # A retained light head may already be mature and stay forever.
        if len(p.files)>9 or p.owner.uid in self.sat:
            return None
        stamp,when,a,target=self.plans[p.owner.uid]
        if stamp!=self.now or not p.files or p.files[-1].end!=p.end:
            return None
        files=[]
        for i,f in enumerate(p.files):
            if i and (len(f.atoms)!=1 or f.bundles or f.atoms[0].issue!=self.t
                      or f.atoms[0].canceled):
                return None
            files.append((f.duty,f.main,f.mass,max(f.end-self.now,0)))
        return (tuple(files),when-self.now,a,p.files.index(target),p.end-self.now)

    def record(self,p):
        return (self.now,p.end,self.issued,self.files_created,
                tuple(f.uid for f in p.files),tuple(getattr(self,x) for x in self.cyclic))

    def jump(self,p,prior):
        then,deadline,issued,serial,old_ids,totals=prior
        turn=self.now-then
        count=self.issued-issued
        assert count>0 and self.files_created-serial==count
        assert self.now>then and p.end-deadline==turn
        # Stop strictly before any input, external alarm, or takeover.
        room=Q(self.t+1)-self.now
        for other in self.pools:
            if other is not p:
                room=min(room,self.plans[other.owner.uid][1]-self.now,other.end-p.end)
        if room<=turn:
            return False
        ratio=room/turn
        periods=(ratio.numerator-1)//ratio.denominator
        dt=periods*turn
        added=periods*count
        assert periods>0 and dt<room
        # Only newly issued files are translated. An untouched head retains
        # its exact absolute clock and identity relative to all other pools.
        for i,f in enumerate(p.files):
            if old_ids[i]==f.uid:
                if i or f.end>then:
                    return False
            elif (f.uid<=serial or len(f.atoms)!=1 or f.bundles
                  or f.atoms[0].uid<issued or f.atoms[0].canceled):
                return False
        prev=p.owner.uid
        stamp,when,a,target=self.plans.pop(prev)
        for i,f in enumerate(p.files):
            if old_ids[i]==f.uid:
                self.stats['held_head']+=1
                continue
            atom=f.atoms[0]
            atom.uid+=added
            atom.issued_at+=dt
            atom.end+=dt
            f.uid+=added
        self.plans[p.owner.uid]=(stamp+dt,when+dt,a,target)
        self.now+=dt
        self.issued+=added
        self.files_created+=added
        self.events+=added
        self.skipped+=added
        self.jumps+=1
        self.signatures[len(p.files)]+=1
        for name,old in zip(self.cyclic,totals):
            value=getattr(self,name)
            setattr(self,name,value+periods*(value-old))
        return True

    def advance(self,prices):
        self.w,self.c,self.real=envelope(prices,self.w,self.check)
        self.t+=1
        assert self.now==self.t
        batch=self.u^(len(self.w)-1)
        self.u|=batch
        if batch:
            self.B0+=self.c[batch]
            self.screen_old()
            self.batches.append(batch)
            self.events+=1
            self.explicit+=1
            if self.c[batch]:
                self.activate(batch,self.now)
            else:
                self.park(batch)
        seen={}
        self.run=0
        while self.pools:
            p=min(self.pools,key=lambda pool:(self.plans[pool.owner.uid][1],pool.owner.uid))
            due=self.plans[p.owner.uid][1]
            if due>=self.t+1:
                break
            assert due>=self.now
            self.now=due
            rank=len(self.pools)+sum(len(x.files) for x in self.pools)
            before=self.events
            self.renew(p)
            step=self.events-before
            self.explicit+=step
            rank2=len(self.pools)+sum(len(x.files) for x in self.pools)
            assert rank2<=rank
            if rank2<rank:
                seen.clear()
                self.run=0
                self.structural+=1
                continue
            active=self.pools[-1]
            assert active.end==min(x.end for x in self.pools)
            self.run+=step
            self.longest=max(self.longest,self.run)
            if self.guard is not None and self.run>self.guard:
                raise RuntimeError('extra explicit events',self.run,len(active.files))
            key=self.fingerprint(active)
            if key is None:
                continue
            prior=seen.get(key)
            if prior and self.jump(active,prior):
                seen.clear()
                self.run=0
            else:
                seen[key]=self.record(active)
                self.table_peak=max(self.table_peak,len(seen))
        self.now=Q(self.t+1)
        out={f.main for f in self.files() if f.main}
        if self.zero:
            out.add(self.archive)
        assert union(out)==self.u
        assert self.retired+sum(f.mass for f in self.files())==self.W+self.P
        assert self.events==self.explicit+self.skipped
        added=out-self.previous
        bill=sum(self.w[z] for z in added)
        self.rawbuild+=bill
        self.build=self.rawbuild
        self.peak=max(self.peak,bill)
        self.count+=len(added)
        self.width=max(self.width,len(out))
        self.read+=len(out)
        self.previous=out
        cover=tuple(sorted(out))
        if self.keep:
            self.path.append(cover)
        return cover

    def trace(self):
        return Trace(self.rawbuild,self.read,tuple(self.path),
                     max_components=self.width,peak_build=self.peak,
                     builds=self.count,steps=self.t+1)
