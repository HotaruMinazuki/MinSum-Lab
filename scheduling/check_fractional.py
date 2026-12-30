"""Enumerate every representative decision on small fixed-weight inputs."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from random import Random
import sys
sys.dont_write_bytecode = True
from check_paired import score,cover_dp,opt_cost
from fractional import Fractional


class Branch(Exception):
    pass


class Exact(Fractional):
    def __init__(self,choices):
        super().__init__()
        self.choices = iter(choices)

    def choose(self,p):
        selected = next(self.choices,None)
        if selected is None:
            raise Branch(p)
        return selected


def one(rows,stats):
    work = [(Q(1),())]
    cost = prob = Q(0)
    ledger = None
    while work:
        factor,choices = work.pop()
        a = Exact(choices)
        try:
            path = [a.next(row) for row in rows]
        except Branch as err:
            p, = err.args
            assert 0<p<1
            work.extend(((factor*p,choices+(True,)),(factor*(1-p),choices+(False,))))
            continue
        stats['leaves'] += 1
        assert score(rows,path).cost==a.cost
        final = (a.H,a.init,a.S,a.V,a.prepaid,a.virtual_reads,a.good,a.busy)
        if ledger is None:
            ledger = final
        assert ledger == final
        prob += factor
        cost += factor*a.cost
    assert prob==1
    assert cost <= a.expected_bound <= 4*a.H-a.init+a.good
    opt = opt_cost(rows,fast=False)
    assert a.init+a.S+a.good <= opt
    assert cost <= 4*opt
    if len(a.weights)<=3:
        assert opt==cover_dp(rows).cost
        stats['general_dp'] += 1
    stats['busy_zero_runs'] += a.busy>0
    stats['idle_zero_runs'] += a.good>0
    stats['runs'] += 1
    stats.update(a.stats)
    return cost/opt if opt else Q(0)


def cases():
    for v in product((None,0,1,3),repeat=3):
        yield [() if x is None else (x,) for x in v]
    yield [(12,),(9,),(1,),(8,),(1,),(1,),(5,),(8,),(8,),(12,),(5,),(1,)]
    yield [(0,2,1),(),(3,0),(1,),(0,),(),(),(0,4)]
    rng = Random(228)
    for i in range(72):
        values = (0,1,1,2,3,5,Q(5,2),8,11)
        yield [tuple(rng.choice(values) for _ in range(rng.choice((0,1,1,1,2))))
               for _ in range(7+i%5)]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    stats = Counter()
    peak = max(one(rows,stats) for rows in cases())
    assert stats['leaves']>stats['runs']
    assert all(stats[k] for k in ('piece_splits','partial','overlap','busy_zero_runs','idle_zero_runs'))
    print(json.dumps(dict(seed=228,bound=4,observed_peak=str(peak),stats=stats),indent=2))
