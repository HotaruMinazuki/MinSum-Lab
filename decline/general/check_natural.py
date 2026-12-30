"""Zero-price and arbitrary overlapping-comparator stress tests."""
from collections import Counter
from random import Random
from audit import random_case,weighted
from check_single import one,all_histories
from natural import Natural,bound


def main():
    bound(Natural)
    meter=Counter()
    for rows,paths in all_histories():
        one(rows,paths,meter,Natural)
    rng=Random(97234)
    for _ in range(250):
        rows,paths=random_case(rng)
        one(rows,paths,meter,Natural)
    for count in range(1,7):
        rows=[(0,)*(1<<j) for j in range(1,count+1)]+[(0,)*(1<<count)]*50
        a=one(rows,[[(len(r)-1,) for r in rows]],meter,Natural)
        assert a.events==count and a.rawbuild==0 and a.idle==len(rows)
    # Several nonempty arrivals turn free while waiting for a scheduled pair.
    for span in range(3,10):
        rows=weighted([20,16,200]+[None]*span)+[(0,)*8]*70
        a=one(rows,[[(len(r)-1,) for r in rows]],meter,Natural)
        assert a.zero==7 and not a.pools and a.idle
    print(dict(meter))
    for name in ('pairs','single_at_crossing','pairs_absorb','pairs_ghost_first',
                 'pairs_ghost_second','zero_actions','archive_spare'):
        assert meter[name],name
    # A long all-zero run has no internal renewals.
    a=Natural()
    for _ in range(10000):
        a.advance((0,0))
    print('10000 free steps: total events',a.events,'writes',a.rawbuild,'idle',a.idle)
    assert a.events==1 and a.rawbuild==0 and a.idle==10000
    print('PASS')


if __name__=='__main__':
    main()
