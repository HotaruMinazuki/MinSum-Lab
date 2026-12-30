"""Verify delayed paid-price feedback and the equivalent two-quote mode."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds.schedules import convert, occurrences
from decline.general.one import One, Quoted
from decline.general.check_linear import (deals,check_rows,block,set_dp,rectangle_dp,
                                          full_path,varied_path,members,union,validate)

A=Q(13,8)
H=Q(236,45)
C=Q(885323,1200)
U=C/19
Cap=C+U+39+A*H*Q(84,5)
Reads=2+A*(16+80*H)


def certify(a,batches,price,path,source,offset,meter):
    units=lambda t,x: int(64*price(t,x))+offset if x else 0
    raw=sum(price(t,x) for t,_,x in occurrences(source))
    R=sum(map(len,source))
    B=sum(units(t,x) for t,_,x in occurrences(source))
    assert B<=64*raw+offset*R
    cmp=convert(batches,source).history
    assert sum(map(len,cmp))<=R
    times=[t for t,x in enumerate(batches) if x]
    old=[];fees=[];best=[];full=[];native=[]
    for t in times:
        owner,=[x for x in cmp[t] if x&batches[t]]
        old.append(owner^batches[t])
        fees.append(units(t,old[-1]))
        full.append(units(t,union(batches[:t+1])))
        native.append(units(t,batches[t]))
        best.append(min(full[-1],native[-1]))
    assert sum(fees)<=B and sum(best)<=B
    W=P=rent=billed=0
    perread=defaultdict(dict)
    scales=Counter()
    V=a.stats['V']
    J=a.stats['J']
    for ii,(time,anchor,M,core) in enumerate(a.epochs):
        stop=a.epochs[ii+1][0] if ii+1<len(a.epochs) else len(path)
        assert core.t==stop-time-1 and anchor+core.m<=len(times)
        assert M<=full[anchor-1]
        j=core.stats['B0']
        assert 19*j<M
        if ii+1<len(a.epochs):
            t,new,N,_=a.epochs[ii+1]
            prior=sum(best[anchor:new])
            assert new==anchor+core.m+1
            if any(full[z]<native[z] for z in range(anchor,new)):
                assert N<=prior
                meter['discount']+=1
            else:
                assert j<=prior and M<=38*prior and N<=M+prior
                meter['regular']+=1
            assert C*j+(1+U)*N-U*M<=(C+U+39)*prior
        W+=core.stats['W']
        P+=core.stats['P']
        groups=defaultdict(list)
        for p,retired,at in core.retired:
            token=p.token
            bit=batches[times[anchor+token.age]]
            contact=next((i for i in range(p.issued,retired) if old[anchor+i]&bit),None)
            if contact is None:
                owner,=[s for s in cmp[times[anchor+p.issued-1]] if s&bit]
                shift=1024*(time+1)
                perread[owner][ii,p.number]=p.service+shift,p.due+shift
                rent+=p.mass
                continue
            local,Y,_,_,tokens,*_=core.snapshots[contact]
            assert time+1+local==times[anchor+contact]
            assert token in tokens
            load=sum(x.mass for x in tokens if x.age>=token.age)
            L=1<<(load.bit_length()-1)
            groups[L,block(Y,L)].append((p,retired,contact))
            billed+=p.mass
        for (L,num),items in groups.items():
            current=[i for i,(_,Y,*_) in enumerate(core.snapshots) if block(Y,L)==num]
            lo,hi=current[0],current[-1]
            distinct={p.token for p,_,_ in items}
            assert all(x.age<lo for x in distinct)
            assert 9*sum(x.mass for x in distinct)<=20*L
            total=sum(p.mass for p,_,_ in items)
            assert 45*total<=236*L
            if hi+1==core.m:
                kind='end'
            else:
                _,_,z,k,tokens,start,q,K,r=core.snapshots[hi+1]
                if z>=L:
                    kind='large'
                else:
                    assert k==L and start>=max(p.token.age for p,_,_ in items)
                    if K:
                        assert 3*K>=2*L
                        kind='hit'
                    else:
                        assert 3*q>=L
                        assert all(5*L<=42*(fees[anchor+i]+r) for _,_,i in items)
                        kind='cost'
            scales[kind]+=L
            meter[kind]+=1
    assert V+C*J<=(C+U+39)*B
    assert P<=J
    for events in perread.values():
        windows=sorted(events.values())
        assert all(i[1]<=j[0] for i,j in zip(windows,windows[1:]))
    assert rent<=1024*R and W<=J+P+rent+billed
    assert scales['end']<=2*J
    assert scales['large']<=64*J+80*64*R
    assert scales['hit']<=3*J
    assert 5*scales['cost']<=84*(B+J)
    assert billed<=H*sum(scales.values())
    cost=sum(price(t,x) for t,_,x in occurrences(path))+sum(map(len,path))
    assert 64*cost<=V+J+A*W+Q(37,16)*P+2*64*R
    assert cost<=Cap*raw+(Reads+offset*Cap/64)*R<=959*(raw+R)
    meter['paths']+=1


def run(batches,price,sources,meter,rng=None):
    a=One(audit=True,history=True)
    b=Quoted(audit=True)
    arrivals=[];paid=None
    path=[]
    for t,f in enumerate(batches):
        if f:
            arrivals.append(f)
        history={}
        def quote(i,j):
            assert f and 0<=i<j<=len(arrivals)
            if (i,j) not in history:
                raw=price(t,union(arrivals[i:j]))
                if rng:
                    y=128*raw
                    observed=rng.choice((max(0,-int(-(y-1)//1)),int(y+1)))
                    assert abs(observed-y)<=1
                    history[i,j]=observed//2
                else:
                    history[i,j]=int(64*raw)
            return history[i,j]
        before=a.stats['queries']
        x=a.advance_floor(bool(f),quote,paid)
        assert a.stats['queries']-before<=int(bool(f))
        before=b.stats['queries']
        y=b.advance_floor(bool(f),quote)
        assert b.stats['queries']-before<=2*int(bool(f))
        assert x==y and a.commit==b.commit
        if f:
            assert a.commit in x
            paid=quote(0 if a.pending[0] else a.m-1,a.m)
        else:
            assert not a.commit
            paid=None
        path.append(frozenset(union(arrivals[k.bit_length()-1] for k in members(z)) for z in x))
        validate(path[-1],union(arrivals))
    # Settle the last already-paid price for the proof trace only.
    a._settle(paid)
    for c in sources:
        certify(a,batches,price,path,[frozenset(x) for x in c],2 if rng else 1,meter)
    meter['cases']+=1
    meter['steps']+=len(batches)
    meter['fresh']+=len(arrivals)
    meter['anchors']+=a.stats['anchors']
    meter['queries']+=a.stats['queries']
    meter['two_queries']+=b.stats['queries']
    meter['noisy']+=int(bool(rng))
    for _,_,_,core in a.epochs:
        meter['hits']+=core.stats['hits']
        meter['pairs']+=core.stats['pairs']


def main():
    rng=Random(122731)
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
    for i in range(42):
        n=48 if i%3 else 100
        batches=[1<<b for b in range(n)]+[0]*12
        values=[(1000000,800,5000,25000)[i%4]]+[rng.choice((3,7,12,28,60,180)) for _ in range(n-1)]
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
    print('combined',dict(meter))
    for k in ('discount','regular','pairs','hits','large','cost','end'):
        assert meter[k],k
    print('PASS')


if __name__=='__main__':
    main()
