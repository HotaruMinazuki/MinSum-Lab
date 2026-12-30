"""Exact, low-memory checks of the nonincreasing-weight extension."""
from collections import Counter
from fractions import Fraction as Q
import json
import random
import sys
sys.dont_write_bytecode = True
from check_paired import as_batches, score, cover_dp
from precursor import run_rows


def cases():
    yield [(3,),(0,),(0,),(0,)]
    yield [(0,),(0,),(0,3),(0,2),(0,2)]
    yield [(3,),(3,2),(2,2),(2,1),(1,1),(1,1)]
    yield [(1,4),(1,4,9),(1,1,9),(1,1,2,5),(1,1,1,5,6)]
    yield [(12,),(10,3),(2,3,14),(1,1,14),(1,1,3,7),(1,1,1,1)]
    rng = random.Random(904)
    for i in range(120):
        row = []
        rows = []
        for _ in range(8+i%9):
            for j,x in enumerate(row):
                if rng.random() < .31:
                    row[j] = max(Q(1,4),x*rng.choice((Q(1,4),Q(1,2),Q(3,4))))
            n = rng.choice((0,0,0,1,1,1,2))
            if i < 32:
                n = min(n,3-len(row))
            row.extend(rng.choice((1,2,3,5,7,9,13)) for _ in range(n))
            rows.append(tuple(row))
        yield rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    stats = Counter()
    peak = Q(0)
    for rows in cases():
        a,path = run_rows(rows)
        stats.update(a.stats)
        stats['runs'] += 1
        if a.rebate:
            stats['positive_rebate_runs'] += 1
        for g in a.groups.values():
            if g.billed and not g.source:
                stats['billed_terminal'] += 1
                if g.extension:
                    stats['billed_extended_terminal'] += 1
        batches = as_batches(rows,False)
        assert score(batches,path).cost == a.cost
        if len(a.actual) <= 3:
            opt = cover_dp(batches).cost
            assert a.B+a.S <= (1+a.epsilon)*opt
            assert a.cost <= Q(83,18)*opt
            if opt:
                peak = max(peak,a.cost/opt)
            stats['unrestricted_dp'] += 1
    assert all(stats[k] for k in ("lossy_service","reuse","overflow","joined","packed",
                                  "extended","lossy_activation","repeat","billed_terminal"))
    print(json.dumps(dict(seed=904,bound="83/18",peak_dp_test_only=str(peak),
                          events=stats),indent=2))
