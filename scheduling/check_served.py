"""Target the same-time, held, interrupted, and partially served cases."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from random import Random
import json
from check_precursor import cases,cover_dp,opt_cost,score
from served import run


def probes():
    examples = {
        'old_obstruction':[1,1,1],
        'overlap':[10,25,60,200],
        'early':[4,'2.9','6.5'],
        'early_interrupted':[4,'2.9','6.5',20],
        'early_park':[4,'2.9','6.5',6],
        'high_one':[20,'18.9','17.8','16.7','15.6',88],
        'high_one_interrupted':[20,'18.9','17.8','16.7','15.6',88,200],
        'high_two':['15.5','14.2','29.5'],
        'high_two_interrupted':['15.5','14.2','29.5',60],
        'zeroes':[0,0,0,4,'2.9','6.5',0,0]}
    for name,data in examples.items():
        yield name,[(Q(w),) for w in data]+[()]*18
    for data in cases():
        yield None,data
    for vals in product((1,2,4,7),repeat=4):
        yield None,[(x,) for x in vals]+[(),()]
    rng = Random(418)
    for i in range(70):
        rows = []
        for j in range(9+i%6):
            if rng.random()<.2:
                rows.append(())
                continue
            w = Q(rng.randrange(0,90),10)
            if rng.random()<.3:
                rows.append((w/7,6*w/7))
            else:
                rows.append((w,))
        yield None,rows


def check():
    stats = Counter()
    over_opt = Q(0)
    details = {}
    for label,rows in probes():
        try:
            a,path = run(rows)
        except Exception:
            print(label,rows)
            raise
        stats.update(a.stats)
        stats['runs'] += 1
        stats['zero_reserved'] += bool(a.G)
        stats['zero_paid'] += bool(a.J)
        assert a.cost==score(rows,path).cost
        optimum = opt_cost(rows,fast=False)
        assert a.B0+a.S+a.G<=optimum
        assert a.cost<=4*optimum
        if optimum:
            over_opt = max(over_opt,a.cost/optimum)
        if len(a.weights)<=3:
            assert optimum==cover_dp(rows).cost
            stats['arbitrary_dp'] += 1
        if label:
            details[label] = dict(online=str(a.cost),opt=str(optimum),
                                  events=a.traces,counts=a.stats)
    assert all(stats[k] for k in ('zero_reserved','zero_paid','swallowed_early',
            'fired_early','completed_late','partial_early','split_unit',
            'fired_hold_one','fired_hold_two','swallowed_hold_one',
            'swallowed_hold_two','park_pack','swallowed_whole','fired_whole'))
    return dict(seed=418,factor=4,observed_peak=str(over_opt),stats=stats,
                fields='s mode f D p b c U deposit',examples=details)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(check(),indent=2))
