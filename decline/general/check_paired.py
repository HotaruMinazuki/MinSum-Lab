"""Audit the two immediate sequential renewals using arbitrary comparators."""
from collections import Counter
from fractions import Fraction as Q
from audit import weighted
from paired import Paired,bound
from check_single import one,all_histories


def main():
    bound()
    meter=Counter()
    for rows,paths in all_histories():
        one(rows,paths,meter,Paired)
    for delta in (-Q(1,100),Q(),Q(1,100)):
        # The first excluded file is exactly at the combined threshold.
        # The middle choice attains the per-pair constant exactly.
        values=[14,5+delta,Q(346,9)+Q(34,9)*delta]
        rows=weighted([z-Paired.epsilon for z in values])
        a=one(rows,[[(1,),(1,2),(1,2,4)]],meter,Paired)
        if delta<0:
            assert a.stats['single_at_crossing']==1
        else:
            assert a.stats['pairs']==1
        if not delta:
            light,heavy=a.atoms[-2:]
            assert light.issued_at==heavy.issued_at==Q(23,8)
            assert light.end==heavy.start
            assert 14+light.wait+heavy.wait==19*a.carry
            print('equal ratio',light.mass,heavy.mass,'waits',light.wait,heavy.wait)
    print(dict(meter))
    for name in ('pairs','single_at_crossing','pairs_absorb','pairs_ghost_first','pairs_ghost_second'):
        assert meter[name],name
    print('PASS')


if __name__=='__main__':
    main()
