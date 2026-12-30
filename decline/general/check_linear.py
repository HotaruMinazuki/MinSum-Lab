"""Check the three-query controller and its actual deferred payment groups."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds.schedules import convert, occurrences
from decline.general.linear import Two, Three, crossed
from sim.model import members, union, validate
from sim.setopt import set_dp, rectangle_dp
from sim.oracle12_audit import deals, check_rows


def block(z,L):
    return (z+L)//(2*L)


def wheel():
    cases = 0
    for x in range(384):
        for z in range(201):
            hit = [1<<j for j in range(11) if (1<<j)>z and
                   block(x,1<<j)!=block(x+z,1<<j)]
            assert len(hit)<=1 and crossed(x,z)==sum(hit)
            cases += 1
    for j in (1,7,16,100,400,1209):
        L=1<<j
        for k in (1,3,9,115):
            for z in (1,L-1,L):
                assert crossed(k*L-z,z)==(L if z<L else 0)
                cases += 1
    print('wheel checks',cases)


def amount(x):
    return int(64*x)+1


def charge(path, price, offset=1):
    raw = upper = 0
    for t,_,s in occurrences(path):
        raw += price(t,s)
        upper += amount(price(t,s))+offset-1
    R = sum(map(len,path))
    assert upper<=64*raw+offset*R
    return raw,upper,R


def certificate(a,batches,price,source,answer,meter,offset):
    raw,B,R = charge(source,price,offset)
    cmp = convert(batches,source).history
    assert sum(map(len,cmp))<=R
    s = a.stats
    two = isinstance(a,Two)
    assert s['K']<=2*s['B0'] and s['P']<=s['B0']
    m = len(a.snapshots)
    fees = [0]*m
    old = [0]*m
    born = [t for t,*_ in a.snapshots]
    if two:
        previous=0
        best=[]
        total=0
        for i,t in enumerate(born):
            u=union(batches[:t+1])
            optimum=min(amount(price(t,batches[t])),amount(price(t,u)))+offset-1
            snap=a.snapshots[i]
            chosen=snap[9]
            if chosen>optimum:
                assert snap[8]=='old' and optimum==amount(price(t,u))+offset-1
                p=snap[6]
                assert p<=sum(best[previous:i])
                previous=i
                net=snap[7]-p if snap[7] else 0
                assert 12*chosen<=2*p+net
                total+=chosen
                meter['misses']+=1
                meter['positive_miss']+=int(bool(snap[7]))
            best.append(optimum)
        assert sum(best)<=B and 12*total<=2*B+s['K']-s['P']
        assert 11*s['B0']<=14*B
    else:
        assert s['B0']<=B
    for i,t in enumerate(born):
        x, = [f for f in cmp[t] if f&batches[t]]
        old[i] = x^batches[t]
        if old[i]:
            fees[i] = amount(price(t,old[i]))+offset-1
    assert sum(fees)<=B
    byread = defaultdict(dict)
    groups = defaultdict(list)
    billed = rented = 0
    for p,retired,at in a.retired:
        x = p.token
        bit = batches[born[x.age]]
        contact = next((i for i in range(p.issued,retired) if old[i]&bit),None)
        if contact is None:
            owner, = [y for y in cmp[born[p.issued-1]] if y&bit]
            assert all(owner in cmp[k] for k in range(p.service//1024,(p.due-1)//1024+1))
            byread[owner][p.number] = (p.service,p.due)
            rented += x.mass
            continue
        t,z,_,_,tokens,*_ = a.snapshots[contact]
        assert x in tokens and at>=1024*t
        load = sum(y.mass for y in tokens if y.age>=x.age)
        L = 1 << (load.bit_length()-1)
        assert L<=load<2*L
        groups[L,block(z,L)].append((p,retired,contact))
        billed += x.mass
    for windows in byread.values():
        spans=sorted(windows.values())
        assert all(i[1]<=j[0] for i,j in zip(spans,spans[1:]))
    assert rented<=sum(y-x for w in byread.values() for x,y in w.values())<=1024*R
    assert s['W']<=s['B0']+s['P']+billed+rented
    sumL = Counter()
    for (L,k),items in groups.items():
        cover = [i for i,(_,z,*_) in enumerate(a.snapshots) if block(z,L)==k]
        lo,hi = cover[0],cover[-1]
        assert a.snapshots[hi][1]-a.snapshots[lo][1] < 2*L
        distinct = {p.token for p,_,_ in items}
        # At snapshot lo only nonempty batches with age < lo are old.
        assert all(x.age<lo for x in distinct)
        assert 9*sum(x.mass for x in distinct)<=20*L
        early,late = set(),set()
        spans = {}
        middle = subtotal = 0
        for p,retired,contact in items:
            subtotal += p.mass
            if p.issued<=lo:
                assert p.token not in early
                early.add(p.token)
            elif retired>=hi+1:
                assert p.token not in late
                late.add(p.token)
            else:
                assert 1024*born[lo] <= p.service < p.due <= 1024*born[hi]
                spans[p.number] = (p.service,p.due)
                middle += p.mass
        spans = sorted(spans.values())
        assert all(i[1]<=j[0] for i,j in zip(spans,spans[1:]))
        assert middle<=sum(y-x for x,y in spans) and 5*middle<=4*L
        assert 45*subtotal<=236*L
        if hi+1==m:
            kind = 'end'
            assert L<=s['B0']
        else:
            t,z,d,h,tokens,j,q,canceled,*more = a.snapshots[hi+1]
            if d>=L:
                kind='large'
            else:
                assert h==L and j is not None
                for p,_,contact in items:
                    assert j>=p.token.age
                if canceled:
                    kind='hit'
                    assert 3*canceled>=2*L and 3*q<L
                elif two and more[0]=='full':
                    kind='fallback'
                    assert L<=18*more[1]<=18*best[hi+1]
                else:
                    kind='cost'
                    assert 3*q>=L
                    for _,_,contact in items:
                        assert 42*fees[contact]>=5*L
        sumL[kind]+=L
        meter['group_'+kind]+=1
        meter['middle']+=len(spans)
        meter['old']+=len(items)
        meter['repeats']+=len(items)-len(distinct)
    assert sumL['end']<=2*s['B0']
    assert sumL['large']<=64*s['B0']+80*64*R
    assert sumL['hit']<=3*s['B0']
    assert sumL['fallback']<=18*B
    assert 5*sumL['cost']<=84*B
    assert 45*billed<=236*sum(sumL.values())
    assert 64*16*answer<=16*s['B0']+26*s['W']+37*s['P']
    if two:
        assert 115200*answer<=192*631999*raw+(83431997+3*631999*(offset-1))*R
        assert answer<=1054*(raw+R)
    else:
        assert 230400*answer<=192*885323*raw+(165727969+3*885323*(offset-1))*R
        assert answer<=738*(raw+R)
    meter['paths']+=1


def state(a):
    def file(f):
        def part(p):
            x = p.token
            return ((x.duty,x.witness) if x else (),p.mass,p.due,p.issued,p.service,p.number)
        return f.surface,f.mass,f.due,tuple(map(part,f.parts))
    return sorted((p.end,p.wake,tuple(map(file,p.files)),tuple(map(file,p.targets)),
                   file(p.extra) if p.extra else ()) for p in a.pools)


def test(batches, price, sources, meter, errors=None,Core=Three):
    a = Core(history=True,audit=True)
    b = Core(audit=True)
    path,seen,arrivals = [],set(),[]
    for t,f in enumerate(batches):
        if f:
            arrivals.append(f)
        def oracle(i,j):
            assert f and (t,i,j) not in seen and 0<=i<j<=len(arrivals)
            seen.add((t,i,j))
            return price(t,union(arrivals[i:j]))
        start=len(seen)
        if errors is None:
            x=a.advance(bool(f),oracle)
            y=b.advance_floor(bool(f),lambda i,j: int(64*price(t,union(arrivals[i:j]))))
        else:
            reported={}
            def quote(i,j):
                v=128*oracle(i,j)
                z=errors.choice((max(0,-int(-(v-1)//1)),int(v+1)))
                assert abs(z-v)<=1
                reported[i,j]=z
                return z
            x=a.advance_observed(bool(f),quote)
            y=b.advance_observed(bool(f),lambda i,j:reported[i,j])
        assert x==y and state(a)==state(b)
        assert len(seen)-start<=Core.max_queries*bool(f)
        path.append(frozenset(union(arrivals[k.bit_length()-1] for k in members(z)) for z in x))
        validate(path[-1],union(arrivals))
        for pool in a.pools:
            for file in pool.all_files():
                for token in file.tokens():
                    witness=union(arrivals[k.bit_length()-1] for k in members(token.witness))
                    assert 64*price(t,witness)<=token.mass
    raw,_,read = charge(path,price)
    answer = raw+read
    for source in sources:
        certificate(a,batches,price,[frozenset(x) for x in source],answer,meter,2 if errors else 1)
    assert len(seen)==a.stats['calls']
    for k in ('calls','issued','hits','pairs','ghosts','replaced','skipped',
              'full','full_hits','old_hits'):
        meter[k]+=b.stats[k]
    meter['peak_calls']=max(meter['peak_calls'],a.stats['peak_calls'])
    meter['steps']+=len(batches)
    meter['cases']+=1
    return answer


def full_path(batches):
    u=0
    for b in batches:
        u|=b
        yield (u,) if u else ()


def varied_path(batches,rng):
    files=[]
    for b in batches:
        if b:
            for _ in range(rng.randrange(len(files)+1)):
                b|=files.pop()
            files.append(b)
        yield tuple(files)


def dense(rng,meter):
    worst=Q(0)
    for i in range(75):
        rows=deals(rng,3 if i%8 else 4,4+i%3,i%3)
        check_rows(rows)
        opt=set_dp(rows)
        alt=rectangle_dp(rows)
        assert alt.cost==opt.cost
        batches=[len(x)-n for n,x in zip([1]+list(map(len,rows)),rows)]
        sources=[opt.covers,alt.covers,full_path(batches),varied_path(batches,rng)]
        value=test(batches,lambda t,x:rows[t][x],sources,meter)
        worst=max(worst,Q(value,opt.cost))
    print('dense exact paths',dict(meter),'max observed',str(worst))


def sparse(rng,meter):
    # A burst followed by many very small births. The first full comparison
    # write is delayed until the burst has ended. The same token can then
    # supply two logically distinct activations in one deferred block.
    batches=[1<<j for j in range(220)]
    prices=[1000]*20+[1]*200
    path=[tuple(batches[:j+1]) if j<20 else ((1<<(j+1))-1,) for j in range(220)]
    def burst(t,x):
        return sum(prices[b.bit_length()-1] for b in members(x))
    test(batches,burst,[path],meter)
    for i in range(42):
        n=48 if i<40 else 128
        batches=[]
        for j in range(n):
            if i%5==0 and j%7==2:
                batches += [0]*(1+j%4)
            batches.append(1<<j)
        batches += [0]*(4 if i%5 else 15)
        size = [sum(bool(b) for b in batches[:t+1]) for t in range(len(batches))]
        costs = [50 if i>=40 else rng.choice((8,12,70,130,200,800,9000)) for j in range(n)]
        def price(t,x):
            expiry=size[t]-1-(6 if i>=40 else (i%7)+1)
            active = (x & ~((1<<max(0,expiry))-1)) if i%4 else x
            raw=sum(costs[b.bit_length()-1] for b in members(active))
            return min(raw,1600) if i%3==0 else raw
        test(batches,price,[full_path(batches),varied_path(batches,rng)],meter)
    print('combined',dict(meter))
    for key in ('group_end','group_large','group_hit','group_cost','middle','repeats',
                'replaced','skipped','pairs','ghosts'):
        assert meter[key]>0,key
    assert meter['peak_calls']==3


def main():
    wheel()
    rng=Random(122504)
    meter=Counter()
    dense(rng,meter)
    sparse(rng,meter)
    noisy=Counter()
    for i in range(20):
        rows=deals(rng,3+i%3,5+i%2,i%3)
        check_rows(rows)
        batches=[len(x)-n for n,x in zip([1]+list(map(len,rows)),rows)]
        test(batches,lambda t,x:rows[t][x],[full_path(batches),varied_path(batches,rng)],noisy,rng)
    for i in range(10):
        batches=[1<<j for j in range(72)]+[0]*8
        weights=[rng.choice((4,50,100,350)) for _ in range(72)]
        def price(t,x):
            return sum(weights[b.bit_length()-1] for b in members(x) if b.bit_length()>=t-i)
        test(batches,price,[full_path(batches),varied_path(batches,rng)],noisy,rng)
    print('noisy quotes',dict(noisy))
    assert noisy['peak_calls']==3 and noisy['hits']
    print('PASS')


if __name__=='__main__':
    main()
