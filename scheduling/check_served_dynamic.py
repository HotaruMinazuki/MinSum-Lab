"""Audit per-record cost declines, including actual loss and reset events."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
from check_paired import as_batches, score, cover_dp, random_rows
from check_precursor_dynamic import cases
from check_bernoulli import falling
from check_served import probes
from served_dynamic import run


def adverse():
    yield 'prior_completed',[(5,),(5,10)]+[(0,10)]*14
    yield 'tiny_missing',[(5,),(5,10)]+[(Q(1,10),10)]*12
    yield 'zero_direct',[(10,),(10,13)]+[(0,13)]*15
    for name,batches in probes():
        if not name:
            break
        rows,row = [],()
        for b in batches:
            row += tuple(b)
            rows.append(row)
        yield name,rows
        if name=='early':
            for i,j in product((0,2,4),(0,Q(1,2),Q(29,10))):
                yield f'early_loss_{i}_{j}',rows[:3]+[(i,j,row[2])]*16
            yield 'interrupted_after_loss',rows[:3]+[(1,2,row[2],20)]*16
        if name=='high_one':
            for left in (0,Q(1,5),Q(29,30)):
                tail = tuple(x if j in (0,5) else x*left for j,x in enumerate(row))
                yield f'one_survives_{left}',rows[:6]+[tail]*18
        if name=='high_two':
            for i,j in product((0,6),(0,1,11)):
                yield f'two_survive_{i}_{j}',rows[:3]+[(i,j,row[2])]*16
    for rows in cases():
        yield None,rows
    for rows in falling():
        yield None,rows
    for values in product((0,1,3,7),repeat=3):
        for i in range(3):
            tail = tuple(x if j!=i else 0 for j,x in enumerate(values))
            yield None,[values[:1],values[:2],values]+[tail]*4
    rng = Random(499)
    for i in range(78):
        yield None,list(random_rows(rng,8+i%8,False))


def check():
    samples = {}
    totals = Counter()
    peak = Q(0)
    for label,rows in adverse():
        try:
            a,path = run(rows)
        except Exception:
            print(label,rows)
            raise
        batches = as_batches(rows,False)
        assert a.cost==score(batches,path).cost
        if len(a.weights)<=3:
            opt = cover_dp(batches).cost
            assert a.B0+a.S+a.G<=opt<=a.cost<=4*opt
            if opt:
                peak = max(peak,a.cost/opt)
            totals['unrestricted_dp'] += 1
        totals.update(a.stats)
        totals['runs'] += 1
        for key in ('transition','G','J','drop','E','extra'):
            totals['positive_'+key] += bool(getattr(a,key))
        if label in ('prior_completed','early_loss_2_1/2','early_loss_0_0',
                     'one_survives_0','one_survives_1/5','two_survive_0_1',
                     'interrupted_after_loss'):
            samples[label] = dict(steps=len(rows),alg=str(a.cost),events=a.traces,
                              receipts=[tuple(map(str,z)) for z in a.records],
                              paid=str(a.extra),expired=str(a.expired),
                              drop=str(a.drop),bridge=str(a.transition))
    assert all(totals[key] for key in ('positive_transition','positive_G','positive_J',
               'positive_drop','positive_E','positive_extra','reset','early_loss',
               'fired_hold_one','fired_hold_two','swallowed_hold_one',
               'swallowed_hold_two','partial_early','swallowed_early',
               'loss_hold_one','loss_hold_two','loss_whole','loss_gap','loss_direct',
               'loss_solo','park_pack'))
    return dict(seeds=[904,877,499],factor=4,observed_dp_peak=str(peak),stats=totals,
                fields='s mode f D p b c U credit',
                receipts='mode f nominal surviving delay K d',examples=samples)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(check(),indent=2))
