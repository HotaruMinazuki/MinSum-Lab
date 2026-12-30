"""Independent event-group audit of GENERAL §§1,5, and free archive refinement.

Supports nonmonotone set prices, genuine non-XOS examples and samples from
arbitrary redundant, nonlaminar offline paths. Uses no scalar item weights in
any comparison proof. The tested online core is the project's sim.general.
"""
from __future__ import annotations
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import sys

if not __package__:
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from sim.general import General


def union(xs):
    y=0
    for x in xs:
        y|=x
    return y


def bits(x):
    while x:
        b=x&-x
        yield b
        x^=b


def segments(path):
    active={}
    for t,files in enumerate((*path,())):
        for s in sorted(set(active)-set(files)):
            yield s,active.pop(s),t-1
        for s in files:
            active.setdefault(s,t)


def rewrite(path,rows,crows,meter):
    """Assign complete build portions to actual continuous source lifetimes."""
    old=0
    times=[]
    for t,(cover,row) in enumerate(zip(path,rows,strict=True)):
        u=len(row)-1
        assert len(cover)==len(set(cover)) and union(cover)==u
        if u!=old:
            times.append(t)
        old=u
    R=sum(map(len,path))
    episodes=list(segments(path))
    B=sum(rows[i][s] for s,i,j in episodes)
    if not times:
        return [None]*len(path),B,R,0,0
    m=len(times)
    sample_times=[min(range(i,j),key=lambda t:len(path[t]))
                  for i,j in zip(times,times[1:]+[len(path)])]
    samples=[path[s] for s in sample_times]
    d=[None]*m
    for s,i,j in segments(samples):
        d[i]=j if d[i] is None else max(d[i],j)
    f=[None]*m
    for i in reversed(range(m)):
        f[i]=m-1 if d[i]==m-1 else max(range(i+1,d[i]+2),key=f.__getitem__)-1
        assert i<=f[i]<=d[i]
        assert all(f[j]<=f[i] for j in range(i+1,f[i]+1))
        if d[i]<m-1:
            assert f[f[i]+1]>=d[i]+1
    nf=[None]*len(path)
    active=[]
    prior=0
    Bp=Rp=0
    causes=defaultdict(set)
    old_contacts=defaultdict(set)
    old_fee=0
    lifetimes={((t,s)):k for k,(s,i,j) in enumerate(episodes) for t in range(i,j+1)}
    for i,(t,end) in enumerate(zip(times,times[1:]+[len(path)])):
        u=len(rows[t])-1
        x=u^prior
        while active and active[-1][2]==i-1:
            x|=active.pop()[0]
        assert all(z[2]>=i for z in active)
        assert x in (u^(len(rows[a-1])-1 if a else 0) for a in times[:i+1])
        active.append((x,t,f[i]))
        Bp+=crows[t][x]
        Rp+=(end-t)*len(active)
        for r in range(t,end):
            nf[r]=(x if r==t else 0,tuple((z,a) for z,a,_ in active))
            assert len(active)<=len(path[r])
        portions=defaultdict(int)
        for b in bits(x):
            owner=next(y for y in path[t] if b&y)
            k=lifetimes[t,owner]
            portions[k]|=b
        total=0
        for k,subset in portions.items():
            s,a,j=episodes[k]
            assert not subset&~s and crows[t][subset]<=rows[a][s]
            total+=crows[t][subset]
            causes[k].add(t)
        assert total>=crows[t][x]
        # The old part alone can be assigned to the previous sample.
        # Verify every potential contact, including components not chosen.
        piece=x&prior
        old_fee+=crows[t][piece]
        if piece:
            assert i>0
            checkpoint=sample_times[i-1]
            price=0
            for y in path[checkpoint]:
                if y&piece:
                    k=lifetimes[checkpoint,y]
                    old_contacts[k].add(t)
                    _,born,drop=episodes[k]
                    assert born<=checkpoint<=drop and checkpoint<t
                    assert crows[t][piece&y]<=rows[born][y]
                    price+=rows[born][y]
            assert price>=crows[t][piece]
        prior=u
    # A stronger check: the bound holds for all possible tie assignments.
    for s,a,j in episodes:
        writes=[t for t in times if a<=t<=j and nf[t][0]&s]
        assert len(writes)<=2,(s,a,j,times,samples,d,f,writes)
        meter['real_episodes']+=1
        meter['two_contacts']+=len(writes)==2
    assert all(len(z)<=2 for z in causes.values())
    assert all(len(z)==1 for z in old_contacts.values())
    assert old_fee<=B
    meter['old_contacts']+=len(old_contacts)
    meter['old_price_tight']+=bool(B and old_fee==B)
    assert Bp<=2*B and Rp<=R
    return nf,B,R,Bp,Rp


class Instrumented(General):
    def __init__(self):
        super().__init__(check=False)
        self.transitions=[]
        self.growth=None
        self.archive_mass=Q()
        self.end_counts=[]
        self.real_carrier={}
        self.actual=[]
        self.extra=0
        self.Q=Q()
        self.joint=False
        self.multiplier=2

    def make_file(self,atoms,bundles):
        f=super().make_file(atoms,bundles)
        # This main component is frozen at actual birth. Canceled records
        # stay visible. An otherwise empty ghost may still carry the zeros.
        m=f.duty|self.zero
        assert self.c[m]==self.c[f.duty]
        self.real_carrier[f.uid]=self.real[m]
        return f

    def flush(self,triggered,fresh):
        before=self.zero
        bound=max([self.now]+[p.end for p in triggered])
        prior=self.M0
        super().flush(triggered,fresh)
        if before!=self.zero:
            z=(self.zero^before)&-(self.zero^before)
            self.growth=(len(self.atoms),z,bound)
            assert bound-self.now<=self.h*(self.M0-prior)
        files=self.files()
        z_needed=self.growth and not any(a.uid>=self.growth[0]
                                       for f in files for a in f.atoms)
        self.transitions.append((self.t,self.now,len(files),self.growth if z_needed else None))

    def advance(self,prices):
        super().advance(prices)
        files=self.files()
        flag=self.growth and not any(a.uid>=self.growth[0]
                                     for f in files for a in f.atoms)
        carriers={self.real_carrier[f.uid] for f in files}|{f.extra for f in files}
        if flag:
            carriers.add(self.real[self.zero])
        carriers.discard(0)
        assert union(carriers)==self.u and len(carriers)<=2*len(files)+bool(flag)
        prior=self.actual[-1] if self.actual else set()
        self.extra+=sum(self.w[s] for s in carriers-prior)
        assert self.extra<=self.paid
        self.actual.append(carriers)
        self.end_counts.append((len(files),self.growth if flag else None))


def payments(g,nf,B,R,Bp,Rp,meter):
    pieces=defaultdict(list)
    rented=defaultdict(list)
    rent=Q()
    atomwise=getattr(g,'atomic_screen',False)
    atom_bills=Counter()
    atomic_due=Q()
    for a in g.atoms:
        if a.canceled or a.retire is None:
            continue
        oldest=a.mask&-a.mask
        t=next((t for t in range(a.issue+1,a.retire+1)
                if nf[t][0]&oldest),None)
        if t is not None:
            assert a.mask & ~nf[t][0]==0
            pieces[t,g.snapshots[t][a.uid]].append(a)
            if atomwise:
                assert g.crows[a.retire][a.mask]<=g.crows[t][a.mask]
                atom_bills[t]+=g.crows[t][a.mask]
                atomic_due+=g.crows[a.retire][a.mask]
        else:
            for t in range(a.issue,a.retire+1):
                lo=max(t,a.start)
                hi=min(t+1,a.end)
                if lo>=hi:
                    continue
                hold=[(f,i) for f,i in nf[t][1] if f&oldest]
                assert len(hold)==1 and hold[0][1]<=a.issue
                rented[t,hold[0]].append((lo,hi))
                rent+=(hi-lo)/g.alpha
        meter['retired_normal']+=1
    grouped=0
    bills=Counter()
    for (t,f),aa in pieces.items():
        assert len({a.event for a in aa})==1
        chosen=union(a.mask for a in aa)
        other=union(g.atoms[uid].mask for uid,k in g.snapshots[t].items()
                    if k==f and g.atoms[uid].mask&~nf[t][0]==0)
        value=g.crows[aa[0].retire][chosen]
        assert value<=g.crows[t][other]
        grouped+=value
        bills[t]+=g.crows[t][other]
        meter['groups']+=1
        meter['joint_groups']+=len(aa)>1
        meter['strict_subadditive_groups']+=value<sum(
            g.crows[aa[0].retire][a.mask] for a in aa)
    weight=getattr(g,'birth_weight',Q(1))
    prior_only=getattr(g,'prior_only',False)
    if prior_only:
        old_price=sum(g.crows[t][nf[t][0]&~b]
                      for t,b in enumerate(g.batches) if b)
        assert old_price<=B
        assert not g.Q and not any(g.reserve)
        for t,(row,batch) in enumerate(zip(g.crows,g.batches)):
            if batch:
                assert atom_bills[t]<=g.kappa*row[nf[t][0]&~batch]
        assert atomic_due<=g.kappa*old_price
    extra=(g.kappa-weight) if atomwise else 0
    if atomwise:
        if not prior_only:
            assert sum(g.reserve)==weight*g.B0+extra*g.Q
        for t,(row,batch) in enumerate(zip(g.crows,g.batches)):
            if batch:
                assert atom_bills[t]+g.reserve[t]<=g.kappa*row[nf[t][0]]
        assert grouped<=atomic_due<=sum(atom_bills.values())
        assert atomic_due+sum(g.reserve)<=g.kappa*Bp
        assert g.W<=g.B0-g.Q+g.P+atomic_due+rent
    for t,price in bills.items():
        q=g.crows[t][g.batches[t]] if g.joint and not prior_only else 0
        assert price+weight*q<=g.kappa*g.crows[t][nf[t][0]]
    assert grouped+(weight*g.B0 if g.joint and not prior_only else 0)<=g.kappa*Bp
    assert g.W<=g.B0-g.Q+g.P+grouped+rent
    meter['rents']+=len(rented)
    # A free explicit archive is needed only with no post-growth unretired
    # atom. Charge the residual to the zero event, then to an unused NF run.
    by_time=defaultdict(list)
    for t,now,n,guard in g.transitions:
        by_time[t].append((now,n,guard))
    paid_archive=free_archive=area=Q()
    for t,(n,flag) in enumerate(g.end_counts):
        prev=g.end_counts[t-1] if t else (0,None)
        events=[(t,*prev),*by_time[t],(t+1,n,flag)]
        for (lo,k,guard),(hi,_,_) in zip(events,events[1:]):
            if hi==lo:
                continue
            assert g.multiplier*n+bool(flag)<=g.multiplier*k+bool(guard)
            area+=(hi-lo)*(g.multiplier*k+bool(guard))
            if not guard:
                continue
            _,z,until=guard
            start=min(hi,max(lo,until))
            paid_archive+=start-lo
            if start<hi:
                held=[h for h in nf[t][1] if h[0]&z]
                assert len(held)==1
                rented[t,held[0]].append((start,hi))
                free_archive+=hi-start
    for t,lo,hi,z in getattr(g,'idle_intervals',()):
        held=[h for h in nf[t][1] if h[0]&z]
        assert len(held)==1
        rented[t,held[0]].append((lo,hi))
        free_archive+=hi-lo
    for intervals in rented.values():
        intervals.sort()
        assert all(a[1]<=b[0] for a,b in zip(intervals,intervals[1:]))
    assert rent*g.alpha+free_archive<=Rp
    assert paid_archive<=g.h*g.M0
    assert sum(map(len,g.actual))<=area<=g.multiplier*g.virtual+paid_archive+free_archive
    if getattr(g,'single',False):
        C=getattr(g,'carry',1+2*g.h)
        A=C+g.alpha/g.h+g.alpha
        D=1+C
        assert 1+(1+g.kappa)*A+(A+D)/(g.kappa-1)==g.cap
        assert A/g.alpha+g.cap*g.epsilon<=g.cap
        assert not paid_archive and free_archive==g.idle
        assert g.W<=g.B0+g.P+g.kappa*old_price+(Rp-free_archive)/g.alpha
        assert g.P*(g.kappa-1)<=g.B0
        cost=g.extra+sum(map(len,g.actual))
        assert cost<=g.B0+A*g.W+D*g.P+free_archive
        assert cost<=g.cap*B+A/g.alpha*R
    elif prior_only:
        A=2+g.alpha/g.h+g.h+g.alpha
        assert (1+g.kappa)*A+(A+2+g.h)/(g.kappa-1)==g.cap
        assert A/g.alpha<=g.cap
        assert g.W<=g.B0+g.P+g.kappa*old_price+(Rp-free_archive)/g.alpha
        assert g.P*(g.kappa-1)<=g.B0
        cost=g.extra+sum(map(len,g.actual))
        assert cost<=A*g.W+(2+g.h)*g.P+free_archive
        assert cost<=g.cap*B+A/g.alpha*R
    elif getattr(g,'strong',False):
        A=2+g.alpha/g.h+g.h+g.alpha
        beta=(A+2+g.h)/(g.kappa-1)
        delta=beta-(weight-1)*A
        gamma=(weight-1)*beta-(1+extra)*A
        assert 2*g.kappa*A+max(0,delta,delta+gamma)<g.cap
        assert A/g.alpha<g.cap
        assert g.W+(1+extra)*g.Q+(weight-1)*g.B0<=g.P+g.kappa*Bp+(Rp-free_archive)/g.alpha
        assert g.P*(g.kappa-1)<=g.B0+(weight-1)*g.Q
        assert g.Q<=g.B0<=B
        cost=g.extra+sum(map(len,g.actual))
        assert cost<=A*g.W+(2+g.h)*g.P+free_archive
        assert cost<=2*g.kappa*A*B+delta*g.B0+gamma*g.Q+A/g.alpha*(R-free_archive)+free_archive
        assert cost<=g.cap*(B+R)
    elif g.joint:
        assert (g.W+g.Q)*(g.kappa-1)<=(
            2*g.kappa**2*B+g.kappa*(R-free_archive)/g.alpha)
        assert g.extra+sum(map(len,g.actual))<=g.cap*(B+R)
    else:
        assert g.extra+sum(map(len,g.actual))<=47*(B+R)
        assert g.build+g.read<=48*(B+R)
    meter['archive_guard']+=bool(paid_archive)
    meter['archive_spare']+=bool(free_archive)


def cases(rows,paths,meter):
    g=CORE()
    for row in rows:
        g.advance(row)
    for path in paths:
        nf,B,R,Bp,Rp=rewrite(path,rows,g.crows,meter)
        assert g.B0<=B
        payments(g,nf,B,R,Bp,Rp,meter)
        meter['paths']+=1
    meter['cases']+=1
    meter['canceled']+=g.stats['canceled_atoms']
    meter['paid_inputs_to_packet']+=bool(g.Q)
    for key in ('packs','empty_packs','advanced_trigger','zero_repack','replaced',
                'immediate','partial_life'):
        meter[key]+=g.stats[key]
    for c,w in zip(g.crows,rows):
        if any(x!=y for x,y in zip(c,w)):
            meter['relaxed_frames']+=1
        if len(c)>=8:
            a,b,z=1,2,len(c)-4
            if 2*c[a|b|z]>c[a|b]+c[b|z]+c[a|z]:
                meter['non_xos']+=1


def allcovers(n):
    u=(1<<n)-1
    sets=range(1,u+1)
    return [path for choice in range(1<<u)
            if union(path:=tuple(x for x in sets if choice>>(x-1)&1))==u]


def close(raw):
    # Min-cost exact-union closure. An explicit item may be a prohibitive
    # purchase on its own while a larger bundle is affordable.
    table=raw.copy()
    for i in range(len(raw)):
        for j in range(i):
            u=i|j
            table[u]=min(table[u],table[i]+table[j])
    assert all(table[i|j]<=a+b for i,a in enumerate(table) for j,b in enumerate(table))
    return tuple(table)


def random_case(rng):
    n=0
    prev=(0,)
    rows=[]
    paths=[[],[]]
    for t in range(rng.randrange(5,14)):
        if t==0 or n<6 and rng.randrange(3):
            n+=1
        u=(1<<n)-1
        raw=list(prev)
        while len(raw)<=u:
            raw.append(rng.randrange(4,120))
        for _ in range(rng.randrange(3)):
            i=rng.randrange(1,u+1)
            raw[i]=rng.randrange(raw[i]+1)
        prev=close(raw)
        rows.append(prev)
        for path in paths:
            files={x for x in path[-1] if rng.randrange(4)} if path else set()
            files.update(rng.randrange(1,u+1) for _ in range(rng.randrange(3)))
            if union(files)!=u:
                files.add(u^union(files))
            path.append(tuple(sorted(files)))
    return rows,paths


def weighted(values, *, discount=0):
    # The first pair saves 'discount' when built together.
    row=(0,)
    rows=[]
    for i,x in enumerate(values):
        if x is not None:
            row+=tuple(v+x-(discount if i==1 and j&1 else 0)
                       for j,v in enumerate(row))
        rows.append(row)
    return rows


def main():
    rng=Random(4723)
    meter=Counter()
    abc=(0,1,1,1,1,1,1,2)
    rows=[abc[:2],abc[:4],abc]
    cases(rows,product(*(allcovers(n) for n in range(1,4))),meter)
    # Unrestricted sample ties, many true reappearances between samples.
    rows=[abc[:2],abc[:4],abc[:4],abc]
    cases(rows,product(*(allcovers(n) for n in (1,2,2,3))),meter)
    # Simultaneous cancellation under a genuinely non-XOS monotone cost.
    weights=[210-13*i for i in range(7)]
    rows=[tuple(sum(weights[j] for j in range(i) if x>>j&1) for x in range(1<<i))
          for i in range(1,8)]
    c=(0,)+tuple([1]*126)+(2,)
    rows.extend([c]*30)
    cases(rows,[[((len(row)-1),) for row in rows]],meter)
    rows=rows[:7]+[(0,)+tuple([1]*254)+(2,)]*26
    cases(rows,[[((len(row)-1),) for row in rows]],meter)
    cases([(0,),(0,),abc[:4],abc,abc,abc],
          [[(),(),(1,2,3),(1,2,6),(1,6),(7,)],[(),(),(3,),(3,4),(3,5,6),(1,7)]],meter)
    # Two still-normal atoms in a single physical file at comparator birth.
    rows=weighted([15,10,100,1]+[None]*18,discount=1)
    cases(rows,[[(1,),(1,2),(1,2,4)]+[(15,)]*19],meter)
    # Two stable pools each have a mature file. The new owner takes both
    # pools and immediately fires, so its epoch has zero length.
    v=getattr(CORE,'immediate_case',None)
    if v is None:
        v=[11,46,9,30,31] if getattr(CORE,'birth_weight',1)>1 else [12,52,10,33,35]
    rows=weighted(v)
    cases(rows,[[(len(r)-1,) for r in rows]],meter)
    for _ in range(360):
        cases(*random_case(rng),meter)
    print(dict(meter))
    print("PASS")


if __name__=='__main__':
    CORE=Instrumented
    main()
