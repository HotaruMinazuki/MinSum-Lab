"""Exact audit of the repeated-transfer rule."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
import json
from cascade import Cascade,run
from check_escrow import cases,rows,as_batches,score,cover_dp,opt_cost,trace,File


def witness(dynamic=False):
    arrivals = {0:Q('67.6'),6:Q('61.08'),16:Q('51.5'),18:Q('49.7'),67:100}
    active = ()
    for t in range(73):
        batch = (arrivals[t],) if t in arrivals else ()
        active += batch
        yield active if dynamic else batch


def local():
    stats = Counter()
    for l in (0,Q(1,4),2,5,8,11,13,15):
        z = Cascade.k*l
        for m,b,x in product(range(0,101,5),range(1,131,4),(0,1,4,12,40)):
            a = Cascade()
            a.weights = [Q(100),z,Q(m),Q(b)]
            rem = [File(1<<i,w,Q(x if i==3 else 0)) for i,w in enumerate(a.weights)
                   if i and w]
            a.arrange(File(1,Q(100),Q(100)),rem,l,rem[0] if l else None)
            stats[a.pools[0].label] += 1
            stats['repeated_pass'] += a.stats['repeated_pass']
    return stats


if __name__=='__main__':
    assert __debug__
    stats = Counter()
    peak = Q(0)
    special = {}
    for dynamic in (False,True):
        extras = [('witness',list(witness(dynamic)))]
        extras.extend((str(x),list(trace(x,dynamic,marked=49))) for x in (None,72,74))
        if dynamic:
            extras.append(('loss',list(trace(None,True,72,49))))
        for name,data in [*extras,*[(None,d) for d in (rows() if dynamic else cases())]]:
            a,path = run(data,dynamic)
            stats.update(a.stats)
            stats['dynamic' if dynamic else 'fixed'] += 1
            batches = as_batches(data,False) if dynamic else data
            assert score(batches,path).cost==a.cost
            if name=='witness':
                assert a.stats['repeated_pass'] and a.stats['pass_triggered']>=2
                special['dynamic' if dynamic else 'fixed'] = a.traces
            opt = opt_cost(batches,fast=False) if name is None and not dynamic else None
            if len(a.actual)<=3:
                ref = cover_dp(batches).cost
                assert opt is None or opt==ref
                opt = ref
                stats['unrestricted_dp'] += 1
            if opt is not None:
                assert a.B+a.S <= (1+a.epsilon)*opt
                assert a.cost<=a.ratio*(1+a.epsilon)*opt
                if opt:
                    peak = max(peak,a.cost/opt)
    assert stats['triple'] and stats['repeated_pass'] and stats['lossy_activation']
    print(json.dumps(dict(positive=str(Cascade.ratio),
                          nonnegative=str(Cascade.ratio*(1+Cascade.epsilon)),
                          events=stats,observed_peak=str(peak),local=local(),
                          columns='s action D L p b f Lchild delay',witness=special),indent=2))
