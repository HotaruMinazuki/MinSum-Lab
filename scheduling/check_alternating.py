"""Small independent parameter regression, capped by the explicit case count."""
from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
import random
from check_paired import as_batches, fixed, random_rows, run, score, opt_cost, cover_dp


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    previous = json.loads(Path(__file__).with_name("check_paired.log").read_text(encoding="utf-8-sig"))
    cases = [[tuple(map(Q,row)) for row in rows] for rows in previous['witnesses'].values()]
    cases.extend([list(fixed([0,None,1,1,2,5,0,0,3,2,1])),
                  [(8,)]*7+[(0,2),(0,2),(0,0)],
                  [(3,),(3,1),(0,1),(0,0)] + [(0,0)]*4])
    r = random.Random(501)
    for i in range(48):
        cases.append(list(random_rows(r, 8+i%5, i%3 == 0)))
    stats = Counter()
    for rows in cases:
        a, path = run(rows, alternating=True)
        fixed_case = all(prev == row[:len(prev)] for prev,row in zip(rows,rows[1:]))
        batches = as_batches(rows,fixed_case)
        assert score(batches,path).cost == a.cost
        if fixed_case:
            assert a.B0+a.S+a.Z <= opt_cost(batches,fast=False)
            stats['static_dp'] += 1
        if len(rows[-1]) <= 3:
            assert a.B0+a.S+a.Z <= cover_dp(batches).cost
            stats['general_dp'] += 1
        stats.update(a.stats)
    assert a.c == Q(405,86)
    print(json.dumps(dict(seed=501, count=len(cases), bound=str(a.c),stats=stats),indent=2))


if __name__ == '__main__':
    main()
