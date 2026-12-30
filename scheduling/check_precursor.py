"""Lightweight exact default regression for the independent precursor rule."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sim.exact import cover_dp, opt_cost
from sim.model import score
from precursor import run


def cases():
    for values in product((None,0,Q(2,3),1,3),repeat=3):
        yield [() if x is None else (x,) for x in values]
    yield [(0,),(0,),(),(0,),(1,),(5,),(1,),(2,),()]
    yield [(3,),(7,),(2,),(1,),(1,),(5,),(3,),(),(1,),(),(1,),(3,),(4,),(),()]
    yield [(0,1,0),(),(0,),(3,2),(),(0,0),(0,),(5,),()]
    rng = random.Random(1214)
    for n in range(96):
        yield [tuple(rng.choice((0,Q(1,3),Q(2,3),1,2,3,5,8,13,21))
                     for _ in range(rng.choice((0,0,0,1,1,1,2))))
               for _ in range(7+n%11)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    stats = Counter()
    peak = Q(0)
    for batches in cases():
        a,path = run(batches)
        stats.update(a.stats)
        stats['runs'] += 1
        assert score(batches,path).cost == a.cost
        opt = opt_cost(batches,fast=False)
        assert a.B+a.S <= (1+a.epsilon)*opt
        assert a.cost <= Q(83,18)*opt
        if opt:
            peak = max(peak,a.cost/opt)
        if len(a.actual) <= 3:
            assert cover_dp(batches).cost == opt
            stats['unrestricted_dp'] += 1
    assert all(stats[k] for k in ("reuse","overflow","joined","packed",
                                  "extended","simultaneous","repeat","zero_followers"))
    print(json.dumps(dict(seed=1214,bound_positive=str(a.ratio),
                          bound_nonnegative="83/18",peak_test_only=str(peak),
                          events=stats),indent=2))
