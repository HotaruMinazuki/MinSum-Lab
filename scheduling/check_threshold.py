"""Exact tests for the fixed-weight three-competitive threshold rule."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from check_served import probes
from check_precursor import score,cover_dp,opt_cost
from threshold import run


def inputs():
    yield 'twice',[ (Q(x),) for x in (2,'5.2','1.05','2.1','1.01','.9') ]
    yield 'tie',[ (Q(x),) for x in (2,'5.2','3.05','2.05','1.01','.9') ]
    for seed,gap,w in product(('1.00','1.01','1.04','1.05'),('.7','.9','1.0'),
                              (0,1,2,8)):
        yield None,[(Q(x),) for x in (2,'5.2','3.05','2.05',seed,gap,w)]+[()]*6
    yield from probes()


def check():
    stats = Counter()
    samples = {}
    peak = Q(0)
    for label,rows in inputs():
        try:
            a,path = run(rows)
        except Exception:
            print(label,rows)
            raise
        assert a.cost==score(rows,path).cost
        opt = opt_cost(rows,fast=False)
        assert a.B0+a.S+a.G<=opt<=a.cost<=3*opt
        if opt:
            peak = max(peak,a.cost/opt)
        if len(a.weights)<=3:
            assert cover_dp(rows).cost==opt
            stats['unrestricted_dp'] += 1
        stats.update(a.stats)
        stats['inputs'] += 1
        stats['positive_G'] += bool(a.G)
        stats['positive_J'] += bool(a.J)
        if label in ('twice','tie'):
            assert a.stats['rescan']==2
            mode,s,e,f,blocks = a.traces[2]
            assert s==5 and e==Q('5.9')
            assert blocks==((e,e+1,16),(e+1,e+3,8))
            assert path[-1]==(24,39)
            if label=='tie':
                assert a.stats['tie_admitted'] and f==Q('5.84')
            else:
                assert f==Q('5.79')
            samples[label] = dict(weights=[str(xs[0]) for xs in rows],files=path,
                                  online=str(a.cost),opt=str(opt),traces=a.traces)
    assert all(stats[k] for k in ('positive_G','positive_J','rescan','multi_stage',
               'park_early','tie_admitted','early_batches','supplements',
               'swallowed_gap','swallowed_cross','cut_piece','partial','park'))
    return dict(factor=3,observed_peak=str(peak),counts=stats,samples=samples)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(check(),indent=2,default=str))
