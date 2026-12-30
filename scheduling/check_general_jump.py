"""Compare complete general-model states before and after event compression."""
from fractions import Fraction as Q
from collections import Counter
from random import Random
import json
import sys
sys.dont_write_bytecode = True
from check_general_strong import cases, additive
from general_jump import JumpWeighted
from general_strong import Weighted


def state(p):
    def file_key(f):
        return (f.uid,f.main,f.duty,f.mass,f.end,tuple(f.bundles),
                tuple((a.mask,a.mass,a.issued_at,a.wait,a.end,a.canceled)
                      for a in f.atoms))
    return (p.events,p.W,p.V,p.P,p.K,p.C,p.zero,
            sorted((pool.end,tuple(sorted(file_key(f) for f in pool.files)))
                   for pool in p.pools))


def inputs():
    for rows,_ in cases(Random(222)):
        yield rows
    for n in range(1,7):
        yield additive([Q(1,4)]*n)
    yield additive([11,46,9,30,31])
    yield additive([10,Q(1,8),Q(1,7),Q(1,9)])


def check():
    total = Counter()
    for rows in inputs():
        x,y = JumpWeighted(check=False),Weighted(check=False)
        for t,row in enumerate(rows):
            assert x.advance(row)==y.advance(row)
            assert state(x)==state(y)
        assert x.stats['explicit_events']+x.stats['jumped_events']==y.events
        total.update(x.stats)
        total['runs'] += 1
    assert all(total[f'jump_{k}'] for k in range(1,5))
    fast = JumpWeighted(check=False)
    for row in additive([Q(1,2**60)]*5):
        fast.advance(row)
    assert fast.stats['explicit_events']<50 and fast.stats['jumped_events']>10**19
    return dict(differential=total,stress=fast.stats)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(check(),indent=2))
