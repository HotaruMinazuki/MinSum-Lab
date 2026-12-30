"""Audit the representative probes independently of the deferred controller."""
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds.schedules import convert
from decline.general.representative import (Representative,layers,candidates,GRID,
                                            SCALE,GIANT,RATIOS)
from decline.general.check_few import (charge,source,state,check_rows,deals,set_dp,
                                        rectangle_dp,members,union,validate,UNITS,
                                        SERVICE,TICKS,k,a,A,D,P,M,mu)

e=Q(1,SCALE)
d=Q(1,33)+2*e*(1+k)
q=k/(1-d)+Q(4+4*e,GIANT)*(1+M)
build=1+D*P+A*(1+P+q)/(1-mu)
read=A/(a*(1-mu))


def block(Y,L):
    return (SCALE*Y+L)//(2*L)


def points(rng):
    assert Q(33,32)**GRID>=2
    for _ in range(2800):
        bits=rng.randrange(1,200)
        Y=rng.getrandbits(bits)
        z=1+rng.getrandbits(rng.randrange(1,120))
        truth=[L for j in range((SCALE*(Y+z)).bit_length()+1)
               if GIANT*(L:=1<<j)>z and block(Y,L)!=block(Y+z,L)]
        assert list(layers(Y,z))==truth and len(truth)<=23
        L=1<<rng.randrange(bits)
        levels=[]
        s=0
        for j in reversed(range(rng.randrange(1,25))):
            s+=rng.randrange(1,L+2)
            levels.append((j,s))
        truth=set()
        for num,den in RATIOS:
            cut=(Q(num,den)-2*e)*L
            for i,(_,mass) in enumerate(levels):
                if mass>=cut:
                    truth.add(i)
                    break
        assert list(candidates(levels,L))==sorted(truth)
    print('boundaries and geometric grids',2800)


def certify(policy,batches,price,path,answer,meter,offset):
    raw,B,R=charge(path,price,offset)
    cmp=convert(batches,path).history
    assert sum(map(len,cmp))<=R
    s=policy.stats
    assert s['B0']<=B and s['P']<=P*B and s['K']<=M*B
    times=[t for t,*_ in policy.snapshots]
    old=[]
    fees=[]
    for t in times:
        x,=[f for f in cmp[t] if f&batches[t]]
        old.append(x^batches[t])
        fees.append(int(UNITS*price(t,old[-1]))+offset if old[-1] else 0)
    assert sum(fees)<=B
    retired=defaultdict(list)
    for p,rank,at,n in policy.retired:
        retired[p.number,rank,at,n].append(p)
    spans=defaultdict(dict)
    expensive=Counter()
    giant=defaultdict(list)
    evend=[Y+b+K for _,_,Y,b,_,K,*_ in policy.events]
    rent=lost=billed=0
    for (number,rank,at,n),parts in retired.items():
        rep=min(parts,key=lambda item:item.token.age)
        amount=sum(p.mass for p in parts)
        orig=rep.token.age
        if rep.issued<rank and number not in policy.marked:
            lost+=amount
            continue
        bit=batches[times[orig]]
        contact=next((i for i in range(rep.issued,rank) if old[i]&bit),None)
        if contact is None:
            owner,=[x for x in cmp[times[rep.issued-1]] if x&bit]
            assert all(owner in cmp[t] for t in range(rep.service//TICKS,(rep.due-1)//TICKS+1))
            spans[owner][number]=rep.service,rep.due
            rent+=amount
            continue
        t,Y,ne,tokens=policy.snapshots[contact]
        assert all(p.token in tokens for p in parts)
        assert ne<n and at>=TICKS*t and orig<contact
        S=sum(x.mass for x in tokens if x.age>=orig)
        L=1<<(S.bit_length()-1)
        group=block(Y,L)
        threshold=((2*group+1)*L+SCALE-1)//SCALE
        bar=bisect_left(evend,threshold)
        ix=min(n-1,bar)
        t,age,current,b,kind,K,tested,tokens,winner,reps=policy.events[ix]
        assert all(p.token in tokens for p in parts)
        assert 0<=current-Y<2*e*L
        now=sum(x.mass for x in tokens if x.age>=orig)
        assert abs(now-S)<2*e*L and K<now
        billed+=amount
        if n-1<=bar:
            assert kind=='handoffs' and orig in reps
            chosen=orig
            meter['direct']+=1
            meter['unclosed']+=int(bar==len(policy.events))
        elif b+K>=GIANT*L:
            giant[L,group].append((amount,parts))
            meter['giant']+=1
            continue
        else:
            assert L in tested
            v=max(Q(r,s) for r,s in RATIOS if r*L<=s*S)
            minimum=(v-2*e)*L
            loads={x.age:sum(y.mass for y in tokens if y.age>=x.age) for x in tokens}
            start=max(j for j,w in loads.items() if w>=minimum)
            assert start>=orig
            if loads[start]>K:
                chosen=start
                meter['grid_bill']+=1
            else:
                chosen=max(j for j,w in loads.items() if w>K)
                assert chosen>=orig and loads[chosen]>=minimum
                meter['neighbor_bill']+=1
        interval=union(batches[t0] for t0 in times[chosen:age-1])
        actual=int(UNITS*price(t,interval))+offset
        load=sum(x.mass for x in tokens if x.age>=chosen)
        assert load<=k*actual
        assert actual<=fees[contact]+2*e*L
        assert S<=k*fees[contact]/(1-d)
        expensive[contact]+=amount
        meter['allocated_parts']+=len(parts)
        meter['atoms']+=1
    assert lost<=mu*s['W']
    for windows in spans.values():
        spans0=sorted(windows.values())
        assert all(i[1]<=j[0] for i,j in zip(spans0,spans0[1:]))
    assert SERVICE*rent<=sum(j-i for w in spans.values() for i,j in w.values())<=TICKS*R
    assert s['W']<=s['B0']+s['P']+lost+billed+rent
    assert all(c<=(k/(1-d))*fees[j] for j,c in expensive.items())
    for (L,_),charges in giant.items():
        tokens=[p.token for _,ps in charges for p in ps]
        assert len(tokens)==len(set(tokens))
        assert sum(x for x,_ in charges)<=(2+2*e)*L
    assert GIANT*sum(L for L,_ in giant)<=2*(s['B0']+s['K'])
    assert billed<=q*B
    assert UNITS*answer<=s['B0']+A*s['W']+D*s['P']
    assert answer<=build*raw+(read+offset*build/UNITS)*R<=12*(raw+R)
    meter['paths']+=1


def run(batches,price,sources,meter,errors=None):
    policy=Representative(history=True,audit=True)
    jumped=Representative(audit=True)
    path,seen,arrivals=[],set(),[]
    for t,f in enumerate(batches):
        if f:
            arrivals.append(f)
        def oracle(i,j):
            assert (t,i,j) not in seen and 0<=i<j<=len(arrivals)
            seen.add((t,i,j))
            return price(t,union(arrivals[i:j]))
        if errors is None:
            x=policy.advance(bool(f),oracle)
            z=jumped.advance_floor(bool(f),lambda i,j:int(UNITS*price(t,union(arrivals[i:j]))))
        else:
            observed={}
            def report(i,j):
                y=128*oracle(i,j)
                result=errors.choice((max(0,-int(-(y-1)//1)),int(y+1)))
                assert abs(result-y)<=1
                observed[i,j]=result
                return result
            x=policy.advance_observed(bool(f),report)
            z=jumped.advance_observed(bool(f),lambda i,j:observed[i,j])
        assert x==z and state(policy)==state(jumped)
        path.append(frozenset(union(arrivals[k.bit_length()-1] for k in members(v)) for v in x))
        validate(path[-1],union(arrivals))
        for p,_ in policy._parts():
            token=p.token
            witness=union(arrivals[b.bit_length()-1] for b in members(token.witness))
            assert UNITS*price(t,witness)<=token.mass
    raw,_,R=charge(path,price)
    for c in sources:
        certify(policy,batches,price,[frozenset(x) for x in c],raw+R,meter,4 if errors else 1)
    assert len(seen)==policy.stats['calls']<=1777*len(arrivals)
    assert policy.stats['issued']==jumped.stats['issued']
    assert policy.stats['representatives']<=len(policy.marked)<=528*len(arrivals)
    for name in ('calls','empty_calls','issued','pairs','skipped','hits','twin',
                 'ghosts','drops','stale','rounds','expansions','handoffs','singleton',
                 'strong','representatives','grid','adjacent'):
        meter[name]+=jumped.stats[name]
    meter['steps']+=len(batches)
    meter['inputs']+=len(arrivals)
    meter['cases']+=1
    meter['noisy']+=int(bool(errors))
    meter['peak_calls']=max(meter['peak_calls'],policy.stats['peak_calls'])
    return raw+R


def main():
    rng=Random(442027)
    print('Q',q,float(q))
    print('C_B',build,float(build))
    for off in (1,4):
        print('C_R',off,read+off*build/UNITS,float(read+off*build/UNITS))
    assert build<Q(11997,1000) and read+4*build/UNITS<Q(11985,1000)
    points(rng)
    meter=Counter()
    for i in range(55):
        rows=deals(rng,3 if i%8 else 4,4+i%3,i%3)
        check_rows(rows)
        opt=set_dp(rows)
        other=rectangle_dp(rows)
        assert opt.cost==other.cost
        batches=[len(x)-n for n,x in zip([1]+list(map(len,rows)),rows)]
        c=[opt.covers,other.covers,source(batches),source(batches,rng)]
        run(batches,lambda t,x:rows[t][x],c,meter,rng if i%2 else None)
    print('dense exact comparison',dict(meter))
    # The large second birth crosses the first token's layer in a giant step.
    batches=[1,2,4]+[0]*5
    run(batches,lambda t,x:6*((x>>1)&1),[source(batches)],meter)
    # An interior grid proposal succeeds. Its immediate older neighbor
    # survives at a price just above the cancellation threshold.
    batches=[1,2,4,8]+[0]*10
    path=source(batches)
    path[1]=(1,2)
    def edge(t,x):
        value=41 if t<3 else Q(368,22)
        return (x&1)+value*((x>>1)&1)+5*(x>>2).bit_count()
    run(batches,edge,[path],meter)
    for i in range(65):
        n=40 if i<58 else 96
        batches=[]
        for j in range(n):
            if j%5==2 and i%4:
                batches += [0]*(1+j%4)
            batches.append(1<<j)
        batches+=[0]*12
        size=[sum(bool(b) for b in batches[:t+1]) for t in range(len(batches))]
        costs=[50 if i>=58 else rng.choice((3,12,30,180,800,1<<16)) for j in range(n)]
        def price(t,x):
            expiry=size[t]-1-(6 if i>=58 else (i%7)+1)
            active=(x & ~((1<<max(0,expiry))-1)) if i%4 else x
            raw=sum(costs[b.bit_length()-1] for b in members(active))
            return min(raw,1600) if i%3==0 else raw
        run(batches,price,[source(batches),source(batches,rng)],meter,rng if i%2 else None)
    print('combined',dict(meter))
    for key in ('hits','empty_calls','skipped','pairs','ghosts','singleton','giant',
                'representatives','grid','adjacent','direct','grid_bill','neighbor_bill'):
        assert meter[key]>0,key
    print('PASS')


if __name__=='__main__':
    main()
