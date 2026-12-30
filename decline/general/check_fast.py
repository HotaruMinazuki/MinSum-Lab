"""Compare all live appointments and immutable copies, including skipped time."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
from audit import weighted,random_case
from check_single import all_histories
from fast import Fast
from natural import Natural


def snapshot(g):
    def atom(a):
        return a.uid,a.mask,a.issue,a.issued_at,a.wait,a.mass,a.end,a.canceled
    def item(f):
        return (f.uid,f.main,f.mass,f.duty,f.end,f.start_suffix,
                tuple(atom(a) for a in f.atoms),tuple(f.bundles))
    def pool(p):
        s,f,a,t=g.plans[p.owner.uid]
        return (p.owner.uid,s,f,a,t.uid,tuple(item(x) for x in p.files))
    return tuple(pool(p) for p in g.pools)


def test(rows,meter):
    x=Natural()
    y=Fast()
    y.guard=200
    for t,row in enumerate(rows):
        raw=x.advance(row)
        fast=y.advance(row)
        assert raw==fast,(t,row,raw,fast)
        assert snapshot(x)==snapshot(y),(rows,t,snapshot(x),snapshot(y))
        for name in ('W','V','P','B0','V0','zero','archive','paid','rawbuild',
                     'events','files_created','matched','fee','closed','closed_time',
                     'prefix_sum','retired','retired_empty'):
            assert getattr(x,name)==getattr(y,name),(t,name,row)
        assert y.issued==len(x.atoms)
        assert y.structural<=3*len(y.batches)
        meter['steps']+=1
    assert sum(map(len,x.actual))==y.read
    meter['cases']+=1
    for name in ('explicit','skipped','events','jumps','structural'):
        meter[name]+=getattr(y,name)
    meter['held_head']+=y.stats['held_head']
    for k,v in y.signatures.items():
        meter[f'cycle_{k}']+=v
    for attr in ('longest','table_peak'):
        meter[attr]=max(meter[attr],getattr(y,attr))
    return y


def main():
    meter=Counter()
    for rows,_ in all_histories():
        test(rows,meter)
    rng=Random(59)
    for _ in range(90):
        rows,_=random_case(rng)
        test(rows,meter)
    # Normalized overdue heads whose old deadline must not move.
    held=test(weighted([Q(1,32),Q(1,40),Q(1,200),Q(2),None,None]),meter)
    assert held.stats['held_head']
    for scale in (Q(1,16),Q(1,32),Q(1,90)):
        test(weighted([scale]*6),meter)
    for _ in range(35):
        vals=[Q(rng.randrange(1,14),rng.randrange(20,120)) for i in range(6)]
        test(weighted(vals+[None]*2),meter)
    print('reference comparisons',dict(meter))
    assert meter['held_head'] and meter['jumps'] and meter['cycle_3']
    # The explicit simulator is intentionally not run for these cases.
    for vals in ([Q(1,2**60)]*7,
                 [Q(1,10**j) for j in (100,96,98,94,97,95)],
                 [Q(1,2**250)]*3+[Q(1,2**300),Q(1,2**240)]):
        g=Fast()
        g.guard=200
        for row in weighted(vals):
            g.advance(row)
        print('tiny steps',len(vals),'explicit',g.explicit,'skipped',g.skipped,
              'jump sizes',dict(g.signatures),'held heads',g.stats['held_head'])
        assert g.explicit<200 and g.skipped>2**60
    print('PASS')


if __name__=='__main__':
    main()
