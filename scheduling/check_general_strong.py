"""Check the combined coefficient, cancellation conservation and residual alarms."""
from fractions import Fraction as Q
from collections import Counter
from random import Random
import sys
import json
sys.dont_write_bytecode = True
from general_strong import run_tables, Strong
from check_general_pool import trials, additive, pay, backup_sources
from sim.setopt import evaluate, rectangle_dp, set_dp


def cases(rng):
    yield from trials(rng)
    # A live packet captured into an ordinary multi-file prefix.
    yield additive([56,40])+[[0]+[1]*7,
          [int(bool(x&7))+500*int(bool(x&8)) for x in range(16)]],False
    # Several live atoms at the same purchase snapshot.
    rows = additive([8,12,100,1])
    yield rows+[rows[-1]]*22,False
    yield [[0],[0],[0],[0,0],[0,0],[0,0,0,0]],True


def check(policy=Strong):
    k,h,alpha = policy.kappa,policy.h,policy.alpha
    L = policy.birth_weight
    A = 2+h+alpha/h+alpha
    beta = (A+2+h)/(k-1)
    write_ratio = 2*k*A+max(0,beta-A*(L-1)+max(0,beta*(L-1)-A))
    read_ratio = A/alpha
    assert 0<h<=Q(1,2) and k>L>=1 and alpha>0
    assert 1<read_ratio<=write_ratio==policy.factor<Q(17401,1000)
    stats = Counter()
    rng = Random(222)
    peak = Q(0)
    for rows,exact in cases(rng):
        a = run_tables(rows,check=len(rows[-1])<=64,policy=policy)
        assert a.trace().cost==evaluate(rows,a.path).cost
        stats.update(a.stats)
        stats['runs'] += 1
        stats['nonmonotone_cases'] += any(x<y for c,w in zip(a.crows,a.rows)
                                            for x,y in zip(c,w))
        sources = backup_sources(a,rng)
        if exact:
            opt1,opt2 = set_dp(rows),rectangle_dp(rows)
            assert opt1.cost==opt2.cost
            sources.extend((opt1.covers,opt2.covers))
            if opt1.cost:
                peak = max(peak,a.trace().cost/opt1.cost)
            stats['dual_exact'] += 1
        for src in sources:
            actual = pay(a,src,stats)
            assert k*a.P<=a.K+L*a.C
            assert a.K+a.C<=a.B0+a.P
            assert (k-1)*a.P<=a.B0+(L-1)*a.C
            assert a.C<=a.B0<=actual.build
            assert a.W+a.C+(L-1)*a.B0 <= a.P+2*k*actual.build+(actual.read-a.good)/alpha
            assert a.trace().cost <= write_ratio*actual.build+read_ratio*(actual.read-a.good)+a.good
    assert all(stats[x] for x in ('bad_intervals','good_intervals','replaced_packet',
                                  'packet_only_release','two_mature','canceled_births',
                                  'zero_resets','packed_bundle','multiple_atoms_one_purchase',
                                  'residual_alarms'))
    return dict(seed=222,bound=str(write_ratio),read_bound=str(read_ratio),
                peak_exact=str(peak),events=stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(check(),indent=2))
