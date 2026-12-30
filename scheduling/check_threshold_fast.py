"""Compare all normalized appointments and fees after every step."""
from collections import Counter
from fractions import Fraction as Q
import json
from threshold_fast import FastThreshold,FastScaled
from threshold import Threshold
from threshold_dynamic import Scaled
from check_threshold import inputs
from check_served_dynamic import adverse
from check_served_fast import adversarial


def examples(fixed):
    for label,rows in inputs() if fixed else adverse():
        if fixed:
            r = ()
            allrows = []
            for batch in rows:
                r += tuple(batch)
                allrows.append(r)
            rows = allrows
        yield rows
    for q in (11,23):
        for label,rows in adversarial(q):
            if label=='nested':
                continue
            if fixed and label in ('mixed','zero'):
                continue
            yield rows
    for w in (Q(1,13),Q(2,17)):
        yield [(31,),(31,w),(31,w,3*w),(31,w,3*w,w),(31,w,3*w,w,0)]


def check(fixed):
    reference,fast = (Threshold,FastThreshold) if fixed else (Scaled,FastScaled)
    stats = Counter()
    for rows in examples(fixed):
        a,b = reference(),fast()
        try:
            for row in rows:
                assert a.next_row(row)==b.next_row(row)
                for key in ('now','pools','cover','H','S','area','built','B0','J','G',
                            'writes','reads','zero_credit','transition','after','native',
                            'duals','free','E','drop','extra','pending','stats'):
                    assert getattr(a,key)==getattr(b,key),key
                if a.pending and a.after:
                    assert a.limit==b.limit
        except Exception:
            print(fixed,rows)
            raise
        stats.update(b.fast)
        stats['inputs'] += 1
        stats['steps'] += len(rows)
        stats['events'] += a.stats['events']
        stats['columns'] += a.stats['columns']
    assert stats['events']==stats['explicit']+stats['skipped']
    assert all(stats[k] for k in ('period_1','period_2','pending','external'))
    huge = {}
    for k,rows in adversarial(10**40):
        if fixed and k in ('zero','mixed'):
            continue
        b = fast()
        for r in rows:
            b.next_row(r)
        assert b.fast['structural']<=3*len(rows[-1])
        assert b.fast['explicit']<500 and b.fast['skipped']>10**38
        huge[k] = dict(steps=len(rows),counts=b.fast)
    return dict(matched=stats,unexpanded=huge)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(dict(fixed=check(True),scaled=check(False)),indent=2))
