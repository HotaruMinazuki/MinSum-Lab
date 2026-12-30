"""Exact scaled and unscaled comparison on arbitrary-cover optima."""
from fractions import Fraction as Q
from collections import Counter
import json
from check_served_dynamic import adverse
from check_paired import as_batches,score,cover_dp
from threshold_dynamic import run


def check():
    stats = Counter()
    peak = Q(0)
    examples = {}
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
            scaled = cover_dp(as_batches(a.rows,False)).cost
            assert a.B0+a.S+a.G<=scaled
            assert a.cost<=a.rate*scaled+a.lam*a.B0
            assert opt<=a.cost<=a.factor*opt
            if opt:
                peak = max(peak,a.cost/opt)
            stats['paired_unrestricted_dp'] += 1
        stats.update(a.stats)
        stats['inputs'] += 1
        for k in ('drop','transition','G','J','E'):
            stats['positive_'+k] += bool(getattr(a,k))
        if label in ('prior_completed','interrupted_after_loss','zero_direct'):
            examples[label] = dict(alg=a.cost,files=path,loss=a.drop,
                                   bridge=a.transition,receipts=a.records)
    assert all(stats[k] for k in ('positive_drop','positive_transition','positive_G',
               'positive_J','positive_E','archived','partial','retained_dead_anchor',
               'swallowed_gap','swallowed_cross','multi_stage','loss_cross','loss_gap'))
    return dict(alpha=a.alpha,factor=a.factor,build=3+a.alpha,read=a.rate,
                peak_tested_only=peak,counts=stats,examples=examples)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(check(),indent=2,default=str))
