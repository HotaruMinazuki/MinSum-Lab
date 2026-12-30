"""Differential tests of the exact period jump and extreme rational inputs."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
import json
from check_served_dynamic import adverse
from served_dynamic import Decaying
from served_fast import FastDecaying


def probes():
    for _,rows in adverse():
        yield rows
    for p in (7,19,31):
        w = Q(1,p)
        yield [(w,),(w,w),(w,w,w),(w,w,w),(w,w,w,w),(w,w,w,w,w)]
        yield [(w,),(w,w),(w,w,w),(w,w,0),(w,w,0),(w,w,0,0)]
        yield [(19,),(19,w),(19,w,0),(19,w,0,w),(19,w,0,w,0)]
        yield [(w,w,w),(w,w,w,w),(w,w,w,w,w),(0,w,w,0,w)]
    r = Random(5051)
    for i in range(22):
        rows,row = [],[]
        for t in range(7+i%4):
            if row and r.randrange(3)==0:
                row[r.randrange(len(row))] = 0
            if not row or r.randrange(4):
                row.append(Q(r.choice((0,1,1,1,2,3,22,89)),13))
            rows.append(tuple(row))
        yield rows


def adversarial(q):
    w = Q(1,q)
    yield 'equal',[(w,)*i for i in range(1,15)]
    yield 'zero',[(w,),(w,w),(w,w,w)]+[(w,w,0)]*5
    yield 'pending',[(w,)+(0,)*i for i in range(12)]
    yield 'mixed',[(50,), (50,w),(50,w,w),(50,w,w,0),(50,w,w,0,w),
                   (41,w,w,0,w),(21,w,w,0,0),(4,w,w,0,0),(0,w,w,0,0)]
    yield 'unequal',[tuple(Q(j,q) for j in range(1,i+1)) for i in range(1,15)]
    yield 'nested',[tuple(Q(1,q**j) for j in range(1,i+1)) for i in range(1,9)]


def check():
    total = Counter()
    for rows in probes():
        a,b = Decaying(),FastDecaying()
        for t,row in enumerate(rows):
            try:
                assert a.next_row(row)==b.next_row(row)
                for key in ('now','pools','cover','H','S','area','built','B0','J','G',
                            'writes','reads','zero_credit','transition','after','native',
                            'duals','free','E','drop','extra','pending','stats'):
                    assert getattr(a,key)==getattr(b,key),key
                if a.pending and a.after:
                    assert a.limit==b.limit
            except Exception:
                print(t,rows)
                raise
        total.update(b.fast)
        total['inputs'] += 1
        total['steps'] += len(rows)
        total['raw_events'] += b.stats['events']
        total['life_columns'] += b.stats['columns']
    assert total['raw_events']==total['explicit']+total['skipped']
    assert all(total[k] for k in ('period_1','period_2','period_3','pending','external'))
    huge = {}
    for key,rows in adversarial(10**40):
        b = FastDecaying()
        for row in rows:
            b.next_row(row)
        assert b.fast['structural']<=3*len(rows[-1])
        assert b.fast['explicit']<500
        assert b.fast['skipped']>10**38
        huge[key] = dict(steps=len(rows),files=len(b.cover),counts=b.fast)
    return dict(seed=5051,matched=total,unexpanded_only=huge)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(check(),indent=2))
