"""Exact history and group-checking for the linear-query, below-12 policy."""
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds.schedules import convert, occurrences
from decline.general.few import Few, Measured, layers, threshold_starts, UNITS, TICKS, SERVICE, SCALE, GRID, KEEP
from sim.model import members, union, validate
from sim.setopt import set_dp, rectangle_dp
from sim.oracle12_audit import deals, check_rows


k,h,a = Q(22,9),Q(10,31),Q(14,75)
A,D = Q(93789,42625),Q(2491,1023)
e,y = Q(1,SCALE),Q(1,GRID)
u = Q(1,148)
assert (1+a/(h*(1+Q(23,66))))**KEEP>=148
g = e*(4+8*e)
d0 = 2*e*(1+k)
d = y+d0
P = 1/(k-1)
M = 1+P
q = k/(1-d)+4*e*k/(1-d0)+4*e+2*(y+6*e)*M/(1-2*e)+g*(1+M)
build = 1+D*P+A*(1+P+q)/(1-u-g)
read = A/(a*(1-u-g))+build/UNITS
mu = Q(1,1250)
assert (1+a/(h*(1+Q(23,66))))**Measured.keep>=1250
mbuild = 1+D*P+A*(1+P+q)/(1-mu-g)
mread = A/(a*(1-mu-g))+4*mbuild/UNITS


def block(Y,L):
    return (SCALE*Y+L)//(2*L)


def points(rng):
    runs=0
    for i in range(2800):
        bits=rng.randrange(1,250)
        Y=rng.getrandbits(bits)
        z=1+rng.getrandbits(rng.randrange(1,150))
        truth=[L for j in range((SCALE*(Y+z)).bit_length()+1)
               if SCALE*(L:=1<<j)>z and block(Y,L)!=block(Y+z,L)]
        assert list(layers(Y,z))==truth and len(truth)<=29
        L=1<<rng.randrange(bits)
        levels=[]
        s=0
        for j in reversed(range(rng.randrange(1,25))):
            s+=1+rng.randrange(L+1)
            levels.append((j,s))
        expected={}
        for r in range(GRID,2*GRID):
            cut=(r*(SCALE//GRID)-2)*L
            for j,s in levels:
                if s*SCALE>=cut:
                    expected[j]=j,s,cut
                    break
        assert list(threshold_starts(levels,L))==list(expected.values())
        runs+=1
    print('odd multiples and threshold grids',runs)


def value(raw):
    return int(UNITS*raw)+1


def charge(path,price,offset=1):
    raw=B=0
    for t,_,s in occurrences(path):
        raw+=price(t,s)
        B+=value(price(t,s))+offset-1
    R=sum(map(len,path))
    assert B<=UNITS*raw+offset*R
    return raw,B,R


def certify(a0,batches,price,source,answer,meter):
    measured=isinstance(a0,Measured)
    offset=4 if measured else 1
    raw,B,R=charge(source,price,offset)
    cmp=convert(batches,source).history
    assert sum(map(len,cmp))<=R
    s=a0.stats
    assert s['B0']<=B and s['P']<=P*B and s['K']<=M*B
    times=[t for t,*_ in a0.snapshots]
    old=[]
    fees=[]
    for t in times:
        x,=[f for f in cmp[t] if f&batches[t]]
        old.append(x^batches[t])
        fees.append(value(price(t,old[-1]))+offset-1 if old[-1] else 0)
    assert sum(fees)<=B
    spans=defaultdict(dict)
    groups=defaultdict(list)
    evend=[Y+b+K for _,_,Y,b,_,K,*_ in a0.events]
    rent=lost=billed=0
    for p,rank,at,n in a0.retired:
        if p.issued<rank and p.number not in a0.marked:
            lost+=p.mass
            continue
        token=p.token
        bit=batches[times[token.age]]
        contact=next((i for i in range(p.issued,rank) if old[i]&bit),None)
        if contact is None:
            owner,=[x for x in cmp[times[p.issued-1]] if x&bit]
            assert all(owner in cmp[t] for t in range(p.service//TICKS,(p.due-1)//TICKS+1))
            spans[owner][p.number]=p.service,p.due
            rent+=p.mass
            continue
        t,Y,ne,tokens=a0.snapshots[contact]
        assert token in tokens and ne<n and at>=TICKS*t and token.age<contact
        load=sum(x.mass for x in tokens if x.age>=token.age)
        L=1<<(load.bit_length()-1)
        groups[L,block(Y,L)].append((p,n,contact,load))
        billed+=p.mass
    assert lost<=(mu if measured else u)*s['W']
    for windows in spans.values():
        spans0=sorted(windows.values())
        assert all(i[1]<=j[0] for i,j in zip(spans0,spans0[1:]))
    assert SERVICE*rent<=sum(j-i for w in spans.values() for i,j in w.values())<=TICKS*R
    assert s['W']<=s['B0']+s['P']+lost+billed+rent
    expensive=Counter()
    pieces=Counter()
    errors=Counter()
    for (L,id0),items in groups.items():
        threshold=((2*id0+1)*L+SCALE-1)//SCALE
        ix=bisect_left(evend,threshold)
        gone=sum(p.mass for p,n,j,S in items if n<=ix)
        assert gone<=2*e*L
        total=sum(p.mass for p,n,j,S in items)
        if ix==len(a0.events):
            assert total==gone
            pieces['terminal']+=L
            meter['terminal']+=1
            continue
        t,age,Y,b,kind,K,tested,tokens,winner=a0.events[ix]
        live=[p.token for p,n,j,S in items if n>ix]
        assert len(live)==len(set(live)) and set(live)<=set(tokens)
        if b+K>=SCALE*L:
            assert total<=(2+4*e)*L
            pieces['giant']+=L
            meter['giant']+=1
            continue
        assert L in tested
        cheap=0
        meter['ordinary']+=1
        for p,n,j,S in items:
            orig=p.token.age
            now=sum(x.mass for x in tokens if x.age>=orig)
            assert abs(now-S)<=2*e*L
            minimum=Q((S*GRID)//L,GRID)*L-2*e*L
            start=max(x.age for x in tokens
                      if sum(z.mass for z in tokens if z.age>=x.age)>=minimum)
            assert start>=orig
            interval=union(batches[t0] for t0 in times[start:age-1])
            actual=value(price(t,interval))+offset-1
            assert actual<=fees[j]+2*e*L
            if k*actual>=minimum:
                assert S<=k*fees[j]+d*L
                if n>ix:
                    expensive[j]+=p.mass
                continue
            assert K>=minimum
            if n>ix:
                assert now-K<=(y+4*e)*L
                cheap+=p.mass
        assert cheap<=(y+4*e)*L
        if K>=(1-2*e)*L:
            pieces['cheap']+=L
            meter['cheap']+=1
        else:
            assert not cheap and all((1-d0)*L<=k*fees[j] for p,n,j,S in items)
            pieces['expensive']+=L
            meter['expensive']+=1
        errors['gone']+=gone
        errors['cheap']+=cheap
    assert all(c<=(k/(1-d))*fees[j] for j,c in expensive.items())
    assert pieces['terminal']<=2*B
    assert pieces['giant']<=2*e*(s['B0']+s['H']+s['K'])
    assert pieces['cheap']<=2*s['K']/(1-2*e)
    assert pieces['expensive']<=2*k*B/(1-d0)
    assert billed<=q*B+g*s['W']
    assert UNITS*answer<=s['B0']+A*s['W']+D*s['P']
    bound=mbuild*raw+mread*R if measured else build*raw+read*R
    assert answer<=bound<=12*(raw+R)
    meter['paths']+=1
    meter['invoices']+=sum(map(len,groups.values()))
    meter['gone']+=int(bool(errors['gone']))
    meter['low_residual']+=int(bool(errors['cheap']))


def state(a):
    def file(f):
        def part(p):
            x=p.token
            return ((x.duty,x.witness) if x else (),p.mass,p.due,p.issued,p.service,p.number)
        return f.surface,f.mass,f.due,tuple(map(part,f.parts))
    return sorted((p.end,p.wake,tuple(map(file,p.files)),tuple(map(file,p.targets)),
                   tuple(map(file,p.extras))) for p in a.pools)


def run(batches,price,sources,meter,errors=None):
    Core=Measured if errors is not None else Few
    policy=Core(history=True,audit=True)
    jumped=Core(audit=True)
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
                y0=128*oracle(i,j)
                result=errors.choice((max(0,-int(-(y0-1)//1)),int(y0+1)))
                assert abs(result-y0)<=1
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
        certify(policy,batches,price,[frozenset(x) for x in c],raw+R,meter)
    assert len(seen)==policy.stats['calls']
    assert policy.stats['issued']==jumped.stats['issued']
    assert policy.stats['handoffs']<=len(policy.marked)
    assert len(policy.marked)<=(2*Core.keep+4)*12*len(arrivals)
    for name in ('calls','empty_calls','issued','pairs','skipped','hits','twin',
                 'ghosts','drops','stale','rounds','expansions','handoffs','singleton'):
        meter[name]+=jumped.stats[name]
    meter['steps']+=len(batches)
    meter['inputs']+=len(arrivals)
    meter['cases']+=1
    meter['peak_calls']=max(meter['peak_calls'],policy.stats['peak_calls'])
    return raw+R


def source(batches,rng=None):
    path=[]
    files=[]
    for x in batches:
        if x:
            k=len(files) if rng is None else rng.randrange(len(files)+1)
            for _ in range(k):
                x|=files.pop()
            files.append(x)
        path.append(tuple(files))
    return path


def dense(rng,meter):
    worst=Q(0)
    for i in range(45):
        rows=deals(rng,3 if i%8 else 4,4+i%3,i%3)
        check_rows(rows)
        opt=set_dp(rows)
        other=rectangle_dp(rows)
        assert opt.cost==other.cost
        batches=[len(x)-n for n,x in zip([1]+list(map(len,rows)),rows)]
        c=[opt.covers,other.covers,source(batches),source(batches,rng)]
        result=run(batches,lambda t,x:rows[t][x],c,meter)
        worst=max(worst,Q(result,opt.cost))
    print('dense exact comparison',dict(meter),'max observed',worst)


def sparse(rng,meter):
    # Choose a fractional cost such that the tiny first part retires just
    # before a physical step boundary, with the heavy second part just after.
    def edge(t,x):
        return sum(costs[b.bit_length()-1] for b in members(x))
    for tail in (0,1):
        batches=[1,2]+[0]*46+[4]+[0]*tail
        costs=[0,Q(65828,256),0]
        path=[(1,)]+[(1,2)]*47+[(7,)]*(1+tail)
        run(batches,edge,[path],meter)
    batches=[1,2,4,8]+[0]*56
    costs=[3,0,150,1]
    run(batches,edge,[source(batches)],meter)
    for i in range(54):
        n=40 if i<50 else 96
        batches=[]
        for j in range(n):
            if j%5==2 and i%4:
                batches += [0]*(1+j%4)
            batches.append(1<<j)
        batches+=[0]*12
        size=[sum(bool(b) for b in batches[:t+1]) for t in range(len(batches))]
        costs=[50 if i>=50 else rng.choice((3,12,30,180,800,1<<16)) for j in range(n)]
        def price(t,x):
            expiry=size[t]-1-(6 if i>=50 else (i%7)+1)
            active=(x & ~((1<<max(0,expiry))-1)) if i%4 else x
            raw=sum(costs[b.bit_length()-1] for b in members(active))
            return min(raw,1600) if i%3==0 else raw
        run(batches,price,[source(batches),source(batches,rng)],meter)
    print('combined',dict(meter))
    for key in ('ordinary','expensive','hits','empty_calls','skipped','pairs','ghosts',
                'singleton','giant','terminal','gone','twin','cheap','low_residual'):
        assert meter[key]>0,key


def main():
    rng=Random(22091)
    print('C_B',build,float(build))
    print('C_R',read,float(read))
    print('measured C_B',mbuild,float(mbuild))
    print('measured C_R',mread,float(mread))
    assert 1<read<build<12
    assert 1<mbuild<mread<12
    points(rng)
    meter=Counter()
    dense(rng,meter)
    sparse(rng,meter)
    noisy=Counter()
    for i in range(36):
        rows=deals(rng,3+i%3,5+i%2,i%3)
        check_rows(rows)
        batches=[len(x)-n for n,x in zip([1]+list(map(len,rows)),rows)]
        c=[source(batches),source(batches,rng)]
        if i%3==0:
            c.append(set_dp(rows).covers)
        run(batches,lambda t,x:rows[t][x],c,noisy,rng)
    for i in range(12):
        batches=[1<<j for j in range(46)]+[0]*9
        weights=[rng.choice((5,12,70,800)) for _ in range(46)]
        def price(t,x):
            return sum(weights[b.bit_length()-1] for b in members(x)
                       if b.bit_length()>=t-i)
        run(batches,price,[source(batches),source(batches,rng)],noisy,rng)
    print('adversarial measurement endpoints',dict(noisy))
    assert noisy['hits'] and noisy['empty_calls']
    print('PASS')


if __name__=='__main__':
    main()
