"""Check all four probe accounts, blocking witnesses and physical charges."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds.schedules import occurrences
from decline.general.blind import Blind
from decline.general.check_linear import (deals,check_rows,block,set_dp,rectangle_dp,
                                          full_path,varied_path,members,union,validate,state)

A=Q(13,8)
H=Q(212,45)
C=1+Q(21,16)+A*(1+Q(473,2)+Q(197,2)*H)
Cap=2+C/19+(38+C)*Q(64,39)
Reads=1+A*(16+144*H)+(38+C)*Q(128,195)


def disjoint(intervals):
    spans=sorted(intervals)
    assert all(b<=c for (a,b),(c,d) in zip(spans,spans[1:]))
    return sum(b-a for a,b in spans)


def packing(core,blocked,meter):
    """Each blocked group belongs to a selected group sharing a prior quote."""
    chosen=[]
    for L,T,B,items in sorted(blocked,key=lambda x:-x[0]):
        for _,_,D,children in chosen:
            if D&B:
                children.append((L,T,B,items))
                break
        else:
            chosen.append((L,T,B,[(L,T,B,items)]))
    meter['selected']+=len(chosen)
    meter['others']+=len(blocked)-len(chosen)
    used=set()
    mass=0
    for L,T,D,children in chosen:
        snap=core.snapshots[T]
        u=snap[0]*1024
        budget=sum(core.offers[s].quote for s in D)
        assert L<=16*budget and not used&D
        used.update(D)
        charge=defaultdict(list)
        for layer,finish,B,items in children:
            s=min(B&D)
            assert layer<=L
            a=1024*core.snapshots[s][0]
            b=a+40*core.offers[s].quote
            assert a<u<b
            for p,_,j in items:
                x=p.token
                assert x in snap[4] and x.age<=s<j
                assert a<1024*core.snapshots[j][0]<b
                charge[x].append((j,s,p))
        assert 32*sum(x.mass for x in charge)<=131*L
        boundary=middle=0
        paid=defaultdict(dict)
        for x,entries in charge.items():
            entries.sort(key=lambda e:e[0])
            boundary+=min(2,len(entries))*x.mass
            sl=min(v for _,v,_ in entries)
            sr=max((v for _,v,_ in entries),
                   key=lambda i:128*core.snapshots[i][0]+5*core.offers[i].quote)
            a=1024*core.snapshots[sl][0]
            b=1024*core.snapshots[sr][0]+40*core.offers[sr].quote
            exceptions=0
            for j,_,p in entries[1:-1]:
                assert x.age<=sl<p.issued-1 and a<=p.service<p.due<=b
                if p.issued-1<=sr and p.due>u:
                    exceptions+=1
                    boundary+=p.mass
                    meter['crossing']+=1
                    continue
                if p.service<u:
                    paid[sl][p.number,0]=p.service,min(u,p.due)
                if p.due>u:
                    assert sr<p.issued-1
                    paid[sr][p.number,1]=max(p.service,u),p.due
                middle+=p.mass
                meter['packed_middle']+=1
            assert exceptions<=1
        assert 2*boundary<=393*budget
        assert middle<=sum(disjoint(v.values()) for v in paid.values())<=40*budget
        mass+=boundary+middle
    assert 2*mass<=473*core.accepted_mass
    return mass


def certify(a,batches,price,path,source,offset,meter):
    units=lambda t,x:int(64*price(t,x))+offset if x else 0
    raw=sum(price(t,x) for t,_,x in occurrences(source))
    R=sum(map(len,source))
    B=sum(units(t,x) for t,_,x in occurrences(source))
    assert B<=64*raw+offset*R
    times=[t for t,x in enumerate(batches) if x]
    best=[];full=[];native=[]
    life=list(occurrences(source))
    bystep=[[] for _ in batches]
    for e,(start,end,x) in enumerate(life):
        for i in range(start,end+1):
            bystep[i].append(e)
    for i,t in enumerate(times):
        full.append(units(t,union(batches[:t+1])))
        native.append(units(t,batches[t]))
        best.append(min(full[-1],native[-1]))
    assert sum(best)<=B
    W=P=rent=billed=packed=0
    E=hot=cool=early=0
    perread={}
    perprobe=defaultdict(list)
    used=set()
    scales=Counter()
    V=anchors=J=discounted_anchors=initial=0
    for ii,(time,anchor,M,core) in enumerate(a.epochs):
        assert M<=full[anchor-1]
        V+=M
        anchors+=M
        j=core.accepted_mass
        offers=core.offers
        assert 19*j<M and j==sum(o.quote for o in offers if not o.reset)
        J+=j
        assert len(offers)==core.m+int(bool(offers and offers[-1].reset))
        last=anchor+len(offers)
        discounted=any(full[z]<native[z] for z in range(anchor,last))
        total=sum(o.quote for o in offers)
        meter['discount' if discounted else 'regular']+=1
        if offers and offers[-1].reset:
            assert M<=19*total
            V+=full[last-1]
            assert full[last-1]<=sum(best[anchor:last])+(0 if discounted else M)
            if ii+1<len(a.epochs):
                _,new,N,_=a.epochs[ii+1]
                assert new==last+1 and N<=full[last-1]+best[last]
        if not discounted:
            E+=total
        else:
            assert M<=sum(best[initial:anchor])
            discounted_anchors+=M
            initial=max(z for z in range(anchor,last) if full[z]<native[z])
        deaths=[]
        for i,o in enumerate(offers):
            t=times[anchor+i]
            assert t==o.t
            touched=[s for s in range(i) if deaths[s]==i]
            warm=sum(offers[s].quote for s in touched if
                     128*(t-offers[s].t)<5*offers[s].quote)
            if o.start==i:
                assert warm==0
            else:
                assert 32*warm<5*o.layer
            stop=next((k for k in range(i+1,len(offers)) if offers[k].start<=i),len(offers))
            deaths.append(stop)
            interval=union(batches[times[z]] for z in range(anchor+o.start,anchor+i+1))
            assert 64*price(t,interval)<=o.quote<=units(t,interval)
            if discounted:
                continue
            owners={e for e in bystep[t-1] if life[e][2]&(interval^batches[t])}
            owners.update(e for e in bystep[t] if life[e][2]&batches[t])
            assert o.quote<=sum(units(life[e][0],life[e][2]) for e in owners)
            endowner=max(owners,key=lambda e:life[e][1])
            if stop==len(offers) or life[endowner][1]<offers[stop].t-1:
                assert not owners&used
                used.update(owners)
                hot+=o.quote
                meter['terminal' if stop==len(offers) else 'hot']+=1
            elif 128*(offers[stop].t-t)>=5*o.quote:
                assert life[endowner][0]<=t and life[endowner][1]>=offers[stop].t-1
                perprobe[endowner].append((t,offers[stop].t))
                cool+=o.quote
                meter['cool']+=1
            else:
                early+=o.quote
                meter['early']+=1
        W+=core.stats['W']
        P+=core.stats['P']
        groups=defaultdict(list)
        for p,retired,at in core.retired:
            token=p.token
            contact=p.issued
            if contact==retired:
                shift=1024*(time+1)
                perread[ii,p.number]=p.service+shift,p.due+shift
                rent+=p.mass
                continue
            assert contact<retired
            local,Y,_,_,tokens,*_=core.snapshots[contact]
            assert time+1+local==times[anchor+contact]
            assert token in tokens
            load=sum(x.mass for x in tokens if x.age>=token.age)
            L=1<<(load.bit_length()-1)
            groups[L,block(Y,L)].append((p,retired,contact))
            billed+=p.mass
        blocked=[]
        for (L,num),items in groups.items():
            current=[i for i,(_,Y,*_) in enumerate(core.snapshots) if block(Y,L)==num]
            lo,hi=current[0],current[-1]
            distinct={p.token for p,_,_ in items}
            assert all(x.age<lo for x in distinct)
            assert 15*sum(x.mass for x in distinct)<=32*L
            total=sum(p.mass for p,_,_ in items)
            assert 45*total<=212*L
            if hi+1==core.m:
                kind='end'
            else:
                T=hi+1
                _,_,z,k,tokens,start,q,K,skip=core.snapshots[T]
                if z>=L:
                    kind='large'
                else:
                    assert k==L and start>=max(p.token.age for p,_,_ in items)
                    if K:
                        assert 5*K>=4*L
                        kind='hit'
                    elif skip:
                        kind='blocked'
                        first=min(c for _,_,c in items)
                        D={s for s in range(start,first) if deaths[s]>T and
                           128*(offers[T].t-offers[s].t)<5*offers[s].quote}
                        assert 16*sum(offers[s].quote for s in D)>=L
                        assert 32*sum(x.mass for x in tokens if x.age>=start)<67*L
                        blocked.append((L,T,D,items))
                    else:
                        assert 5*q>=4*L
                        kind='cost'
            scales[kind]+=L
            meter[kind]+=1
        packed+=packing(core,blocked,meter)
    assert E==hot+cool+early and hot<=B
    assert 5*cool<=128*sum(disjoint(v) for v in perprobe.values())<=128*R
    assert 64*early<=25*E and 39*E<=64*(B+Q(128*R,5))
    assert anchors<=19*E+B and V<=38*E+2*B and J<=E+Q(B,19)
    assert discounted_anchors<=B
    assert P<=J
    assert rent<=disjoint(perread.values())<=1024*R
    assert W<=J+rent+billed
    assert scales['end']<=2*J
    assert scales['large']<=94*J+144*64*R
    assert 4*scales['hit']<=5*J and 4*scales['cost']<=5*J
    assert billed<=H*(sum(scales.values())-scales['blocked'])+packed
    assert billed<=H*(Q(197,2)*J+144*64*R)+Q(473,2)*J
    cost=sum(price(t,x) for t,_,x in occurrences(path))+sum(map(len,path))
    assert 64*cost<=V+J+A*W+Q(21,16)*P+64*R
    assert cost<=Cap*raw+(Reads+offset*Cap/64)*R<=2000*(raw+R)
    meter['paths']+=1


def run(batches,price,sources,meter,rng=None):
    a=Blind(audit=True,history=True)
    b=Blind(audit=True)
    arrivals=[];path=[]
    for t,f in enumerate(batches):
        if f:
            arrivals.append(f)
        history={}
        def quote(i,j):
            assert f and 0<=i<j==len(arrivals) and not history
            raw=price(t,union(arrivals[i:j]))
            if rng:
                y=128*raw
                observed=rng.choice((max(0,-int(-(y-1)//1)),int(y+1)))
                assert abs(observed-y)<=1
                history[i,j]=observed
            else:
                history[i,j]=raw
            return history[i,j]
        mode='advance_observed' if rng else 'advance'
        x=getattr(a,mode)(bool(f),quote)
        y=getattr(b,mode)(bool(f),lambda i,j:history[i,j])
        assert len(history)==int(bool(f))
        assert x==y
        if a.core:
            assert state(a.core)==state(b.core)
            for pool in a.core.pools:
                for file in pool.all_files():
                    for token in file.tokens():
                        real=union(arrivals[a.anchor+k.bit_length()-1] for k in members(token.witness))
                        assert 64*price(t,real)<=token.mass
        path.append(frozenset(union(arrivals[k.bit_length()-1] for k in members(z)) for z in x))
        validate(path[-1],union(arrivals))
    for c in sources:
        certify(a,batches,price,path,[frozenset(x) for x in c],2 if rng else 1,meter)
    meter['cases']+=1
    meter['steps']+=len(batches)
    meter['fresh']+=len(arrivals)
    meter['anchors']+=a.stats['anchors']
    meter['queries']+=a.stats['queries']
    meter['combined']+=a.stats['combined']
    meter['resets']+=a.stats['resets']
    meter['noisy']+=int(bool(rng))
    for _,_,_,core in a.epochs:
        meter['hits']+=core.stats['hits']
        meter['pairs']+=core.stats['pairs']


def main():
    rng=Random(122733)
    meter=Counter()
    print('upper bounds',Cap,Reads+Cap/64,Reads+Cap/32)
    for i in range(50):
        rows=deals(rng,3 if i%9 else 4,4+i%3,i%3)
        check_rows(rows)
        opt,other=set_dp(rows),rectangle_dp(rows)
        assert opt.cost==other.cost
        batches=[len(row)-s for s,row in zip([1]+list(map(len,rows)),rows)]
        run(batches,lambda t,x:rows[t][x],
            [opt.covers,other.covers,full_path(batches),varied_path(batches,rng)],
            meter,rng if i%2 else None)
    print('exact small comparison',dict(meter))
    for i in range(30):
        n=70 if i%3 else 160
        batches=[1<<b for b in range(n)]+[0]*20
        values=[(1000000000,800,5000,25000)[i%4]]+[rng.choice((3,7,12,28,60,180)) for _ in range(n-1)]
        discounts=set() if i%4==0 else {rng.randrange(20,n//2)}
        def price(t,x):
            if t in discounts and x==(1<<min(t+1,n))-1:
                return 0
            old=max((u for u in discounts if u<t),default=-1)
            drop=(t-7) if i%3==0 else -1
            return sum(values[b.bit_length()-1] for b in members(x)
                       if b.bit_length()-1>old and (b==1 or b.bit_length()-1>drop))
        run(batches,price,[full_path(batches),varied_path(batches,rng)],meter,
            rng if i%2 else None)
    for i in range(10):
        n=220
        batches=[1<<b for b in range(n)]+[0]*40
        value=(2,4,6,10,12,23,32,50,80,160)[i]
        def price(t,x):
            many=x if i%2==0 else x & ~((1<<max(0,t-1))-1)
            return 1000000000*(x&1)+value*(many>>1).bit_count()
        separate=[frozenset(1<<b for b in range(min(t+1,n))) for t in range(len(batches))]
        run(batches,price,[full_path(batches),varied_path(batches,rng),separate],
            meter,rng if i%2 else None)
    # A gap lets large probes cool just before the next group boundary.
    for drop in (False,True):
        batches=[1<<b for b in range(33)]+[0]*22+[1<<b for b in range(33,93)]+[0]*8
        def price(t,x):
            weight=0 if drop and t>=33 else 8
            return 1000000000*(x&1)+weight*((x>>1)&((1<<32)-1)).bit_count()+2*(x>>33).bit_count()
        run(batches,price,[full_path(batches),varied_path(batches,rng)],meter)
    print('combined',dict(meter))
    assert meter['queries']==meter['fresh']
    for k in ('discount','regular','pairs','hits','hit','large','cost','end',
              'hot','cool','early','blocked','selected','others','packed_middle'):
        assert meter[k],k
    print('PASS')


if __name__=='__main__':
    main()
