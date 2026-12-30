"""Cross-check physical scores, previous-sample rent and single appointments."""
from collections import Counter
from itertools import product
from random import Random
from fractions import Fraction as Q

from audit import weighted,random_case,allcovers,rewrite,payments,segments
from old_examples import tight,gap,packets
from single import Single,bound
from sim.setopt import evaluate


def one(rows,paths,meter,policy=Single):
    a=policy()
    a.check=True
    for row in rows:
        a.advance(row)
    truepath=[tuple(sorted(c)) for c in a.actual]
    score=evaluate(rows,truepath)
    assert score.cost==a.rawbuild+sum(map(len,truepath))
    for path in paths:
        nf,B,R,Bp,Rp=rewrite(path,a.rows,a.crows,meter)
        assert a.B0<=B
        payments(a,nf,B,R,Bp,Rp,meter)
        actual=sum(rows[t][s] for s,t,u in segments(path))
        assert B<=actual+a.epsilon*R
        A=getattr(a,'carry',1+2*a.h)+a.alpha/a.h+a.alpha
        assert score.cost<=a.cap*actual+(A/a.alpha+a.cap*a.epsilon)*R
        meter['paths']+=1
    meter.update(a.stats)
    meter['cases']+=1
    meter['events']+=a.events
    meter['steps']+=len(rows)
    meter['empty_steps']+=sum(not b for b in a.batches)
    meter['zero_raw_frames']+=sum(any(not x for x in r[1:]) for r in rows)
    meter['raw_nonmonotone']+=sum(
        any(u!=v for u,v in zip(r,c)) for r,c in zip(a.rows,a.crows))
    return a


def all_histories():
    abc=(0,1,1,1,1,1,1,2)
    for sizes in ((1,2,3),(1,2,2,3)):
        yield [abc[:1<<i] for i in sizes],product(*(allcovers(i) for i in sizes))
    for f in (tight,gap,packets):
        rows,path=f()
        yield rows,[path]
    for vals in ([40,25,15],[80,40,20],[20,20,20],[40,28,18],[16,10,8]):
        rows=weighted(vals)+[(0,)+(1,)*15]*15
        yield rows,[[(len(r)-1,) for r in rows]]
    yield [(0,)]*3,[[()]*3]
    yield [(0,0),(0,)*4], [[(1,),(3,)]]
    # An equality of two positive deadlines.
    rows=weighted([Q(121,4),25,10,5,2,1]+[None]*12)
    yield rows,[[(len(r)-1,) for r in rows]]
    rng=Random(4723)
    for i in range(225):
        rows,paths=random_case(rng)
        # A separate unmodified subset retains zero costs. Adding a
        # constant to each nonempty price avoids lengthy near-free cycles
        # in the remainder while preserving R1 and R3.
        if i>=8:
            rows=[(0,)+tuple(z+1 for z in row[1:]) for row in rows]
        yield rows,paths
        if i%5==0:
            # Combine adjacent batches and possible empty steps.
            yield rows[::2],[p[::2] for p in paths]


def main():
    bound()
    meter=Counter()
    for rows,paths in all_histories():
        one(rows,paths,meter)
    print(dict(meter))
    for field in ('prefix_alarm','next_heavier','prefix_heavier','both_small',
                  'ghost','replaced','early','immediate','raw_nonmonotone'):
        assert meter[field],field
    print('PASS')


if __name__=='__main__':
    main()
