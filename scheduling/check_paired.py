"""Reproduce the paired-pool stress tests using only the Python standard library."""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import random
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sim.exact import cover_dp, opt_cost
from sim.model import Decay, score
from paired import run


def fixed(values):
    row = ()
    for x in values:
        if x is not None:
            row += (Q(x),)
        yield row


def as_batches(rows,static):
    out = []
    n = 0
    for i,row in enumerate(rows):
        batch = []
        for j in range(n,len(row)):
            if static:
                batch.append(row[j])
            else:
                changes = tuple((t+1,rows[t][j]) for t in range(i+1,len(rows))
                                if rows[t][j] < rows[t-1][j])
                batch.append(Decay(row[j],changes))
        out.append(tuple(batch))
        n = len(row)
    return out


def random_rows(r, n, static):
    row = []
    values = [0, 0, Q(1,3), Q(2,3), 1, 2, 3, 4, 5, 7, 8, 11, 16]
    for _ in range(n):
        if not static:
            for i,x in enumerate(row):
                if x and r.random() < .25:
                    row[i] = r.choice((0,0,0,0,Q(1,2),Q(3,4)))*x if x>=1 else 0
        row.extend(r.choice(values) for _ in range(r.choice((0,0,0,1,1,1,2,3))))
        yield tuple(row)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--depth',type=int,default=5)
    p.add_argument('--random',type=int,default=2500)
    p.add_argument('--seed',type=int,default=291223)
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError("assertions required")
    rng = random.Random(args.seed)
    tally = {True:Counter(),False:Counter()}
    peaks = {True:Q(0),False:Q(0)}
    witnesses = {}
    def check(rows, static, direct=False):
        rows = list(rows)
        try:
            app, paths = run(rows,static=static)
            batches = as_batches(rows,static)
            assert score(batches,paths).cost == app.cost
            opt = None
            if static:
                opt = opt_cost(batches,fast=False)
            if direct:
                general = cover_dp(batches).cost
                if opt is not None:
                    assert general == opt
                opt = general
                app.stats['exact_general'] += 1
            if opt is not None:
                assert app.B0+app.S+app.Z <= opt <= app.cost <= app.c*opt
                if opt:
                    peaks[static] = max(peaks[static],app.cost/opt)
            for tag in ['blocked','overlap','zero_wait','repeated_pack']:
                if app.stats[tag] and tag not in witnesses:
                    witnesses[tag] = [[str(x) for x in row] for row in rows]
            app.stats['inputs'] += 1
            tally[static].update(app.stats)
        except Exception:
            print("FAILED", static,rows,flush=True)
            raise
    for xs in product((None,0,Q(1,3),1,2,5),repeat=args.depth):
        check(fixed(xs),True,sum(x is not None for x in xs) <= 3)
    for xs in product((None,0,1,3),repeat=3):
        for k in range(3):
            rows = list(fixed(xs))
            tail = rows[-1]
            if k<len(tail):
                tail = tuple(x if j!=k else 0 for j,x in enumerate(tail))
            rows += [tail]*3
            check(rows,False,True)
    check([(8,)]*7+[(0,2),(0,2),(0,0)],False,True)
    for i in range(args.random):
        static = i%4==0
        rows = list(random_rows(rng,rng.randrange(6,26),static))
        check(rows,static,len(rows[-1])<=3)
    assert all(tally[False][k] for k in ('selected','zero_wait','overlap','repeated_pack'))
    print(json.dumps({'args':vars(args),'static':dict(tally[True]),'decay':dict(tally[False]),
                     'static_peak_exact':str(peaks[True]),'decay_peak_direct_only':str(peaks[False]),
                     'witnesses':witnesses},indent=2))


if __name__ == '__main__':
    main()
