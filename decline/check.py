"""Reproducible adverse, exhaustive, random, and independent solver checks."""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import sys

# Import reference solvers read-only. -B also prevents cache writes elsewhere.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sim.model import Decay, KV, run
from sim.verify import verify_dual, verify_kv_reads
from sim.intervals import interval_optimum
from sim.exact import cover_dp
from decline.pools import DeadlinePools, Parameters, run_rows
from decline.audit import audit
from decline.responsibilities import PartialPools


def to_batches(rows):
    groups = []
    prior = 0
    for t, row in enumerate(rows):
        items = []
        for x in range(prior, len(row)):
            drops = tuple((j+1, rows[j][x]) for j in range(t+1, len(rows))
                          if rows[j][x] != rows[j-1][x])
            items.append(Decay(row[x], drops))
        groups.append(tuple(items))
        prior = len(row)
    return groups


def event_rows(length, writes, kills=()):
    row = []
    xs = []
    for t in range(length):
        for u, k in kills:
            if t == u:
                row[k] = 0
        row.extend(writes.get(t, ()))
        xs.append(tuple(row))
    return xs


def scenarios(partial=False):
    yield "zero", [(), (0, 0), (0, 0, 0), (0, 0, 0, 3), (0, 0, 0, 0)]
    yield "boundary", [(F(1),), (F(2,5),1), (0,0), (0,0), (0,0)]
    yield "repair", event_rows(31,{0:[20],13:[8],14:[8],15:[18 if partial else 13]}, [(20,0)])
    yield "synchronous", event_rows(30,{0:[20],15:[13],18:[2]})
    yield "chained", event_rows(38,{0:[20],14:[21],27:[9]})
    yield "zero-guard", event_rows(22,{0:[10]}, [(10,0)])
    yield "many-drops", event_rows(29,{0:[20],3:[3],7:[8],9:[2],12:[1]},
                                    [(4,0),(10,1),(11,2),(15,3),(19,4)])
    yield "tiny", [(F(1,10**50),)]*4+[(F(1,10**50),0)]*3
    yield "tiny-foreign", [(10,), (10,F(1,10**35)), (10,F(1,10**35)),
                           (10,F(1,10**35),1)]*1
    yield "huge", event_rows(10,{0:[10**60],1:[F(7,5)],3:[10**38],6:[1]})
    yield "empty-prefix", [(),(),(),(2,), (2,0), (2,0,3), (1,0,2), (0,0,1)]
    yield "exact-threshold", event_rows(31,{0:[20],10:[20 if partial else 14]})
    yield "equal-deadline", event_rows(26,{0:[20],10:[10]})


def exhaustive(depth, max_records=3):
    levels = (F(0), F(4,5), F(2))
    def visit(previous, xs):
        if len(xs) == depth:
            yield tuple(xs)
            return
        choices = [tuple(w for w in levels if w <= v) for v in previous]
        for row in product(*choices):
            for tail in (((),)+tuple((w,) for w in levels)
                         if len(previous) < max_records else ((),)):
                yield from visit(row+tail, xs+[row+tail])
    yield from visit((), [])


def random_rows(r, size):
    rows = []
    for _ in range(size):
        row = list(rows[-1]) if rows else []
        for i, w in enumerate(row):
            if w and r.randrange(8)==0:
                row[i] = w*r.choice((F(0), F(0), F(1,4), F(1,2), F(2,3), F(7,8)))
        if r.randrange(4):
            row.extend(F(r.randrange(0,37), r.choice((1,2,4,5,8)))
                       for _ in range(1+(r.randrange(6)==0)))
        rows.append(tuple(row))
    return rows


class Checks:
    def __init__(self, partial=False):
        self.policy = PartialPools if partial else DeadlinePools
        self.counts = Counter()
        self.worst = F(0)
        self.example = None
        self.max_certificate = F(0)

    def case(self, rows, *, slow=False, ref=False, unrestricted=False, dp=False):
        p, path = run_rows(rows, audit=True, policy_type=self.policy)
        y = audit(p, path)
        q = p.book
        assert p.p.bound == (5 if self.policy is PartialPools else F(239,35))
        value = sum(map(sum, y))
        self.max_certificate = max(self.max_certificate, q.cost/value if value else F(0))
        self.counts["sequences"] += 1
        self.counts["intervals"] += len(rows)*(len(rows)+1)//2
        for k in ('positive_drops','vanished','overflow','synchronous','chained',
                  'merges','repairs_count'):
            self.counts[k] += getattr(q,k)
        if self.policy is PartialPools:
            self.counts['overlap_steps'] += p.stale_steps
            self.counts['zero_attachments'] += p.zero_attachments
            self.counts['rising_steps'] += p.rising_steps
            self.counts['saved_reads'] += p.saved_reads
        if slow:
            s, chron = run_rows(rows, audit=True, fast=False, policy_type=self.policy)
            y2 = audit(s, chron)
            assert chron == path and y2 == y, (rows, chron, path, y2, y)
            self.counts['literal_replay'] += 1
        if ref or unrestricted or dp:
            xs = to_batches(rows)
            other = verify_dual(xs, y)
            assert other.feasible and other.value == value
            self.counts['external_dual'] += 1
        if unrestricted or dp:
            solution = interval_optimum(xs)
            assert value <= solution.cost <= q.cost <= p.p.bound*solution.cost
            self.counts['interval_opt'] += 1
            ratio = q.cost/solution.cost if solution.cost else F(1)
            if ratio > self.worst:
                self.worst, self.example = ratio, rows
            if dp:
                raw = cover_dp(xs)
                assert raw.cost == solution.cost
                self.counts['all_covers_dp'] += 1
        return q

    def kv(self, r, n):
        for i in range(n):
            xs = []
            for t in range(1,r.randrange(4,18)):
                batch = []
                for _ in range(r.choice((0,1,1,1,2))):
                    key = r.randrange(4)
                    if r.randrange(6):
                        size = F(r.randrange(1,25), r.choice((1,2,4)))
                        marker = min(size,F(r.randrange(2)))
                        expiry = t+r.randrange(5) if r.randrange(3)==0 else None
                        batch.append(KV(key,size,expiry,marker,value=f'v{t}'))
                    else:
                        batch.append(KV.delete(key,r.randrange(3)))
                xs.append(tuple(batch))
            p = self.policy(audit=True)
            trace = run(xs,p,lift=True)
            self.counts['kv_key_checks'] += verify_kv_reads(xs, trace.covers)
            p2, path = run_rows(p.rows,audit=True,policy_type=self.policy)
            y = audit(p2,path)
            assert trace.cost <= p.book.cost == p2.book.cost
            check = verify_dual(xs,y)
            assert check.feasible and trace.cost <= p.p.bound*check.value
            self.counts['kv_traces'] += 1
            if i < 50 and len(xs) <= 6:
                opt = interval_optimum(xs)
                assert check.value <= opt.cost <= trace.cost
                self.counts['kv_interval_opt'] += 1


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("--depth",type=int,default=4)
    cli.add_argument("--random",type=int,default=1500)
    cli.add_argument("--kv",type=int,default=180)
    cli.add_argument("--seed",type=int,default=230817)
    cli.add_argument("--partial", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        raise RuntimeError("checks require Python without -O")
    print("Settings",vars(args))
    r = Random(args.seed)
    checks = Checks(args.partial)
    for tag, rows in scenarios(args.partial):
        q = checks.case(rows, slow=not tag.startswith("tiny"), ref=True)
        if tag == 'repair':
            assert q.repairs_count and q.repairs > 0
        if tag == 'synchronous':
            assert q.synchronous
        if tag == 'chained':
            assert q.chained
        if tag == 'zero-guard':
            assert q.guard_paid and q.guard_dual
        if tag.startswith('tiny'):
            assert q.skipped > 10**30
        print(tag, 'cost', q.cost, 'activations', q.activations, 'skipped', q.skipped)
    if args.depth:
        for i, rows in enumerate(exhaustive(args.depth)):
            checks.case(rows, slow=i%17 == 0, unrestricted=True, dp=i%19 == 0)
        print('After exhaustive', dict(checks.counts))
    for i in range(args.random):
        rows = random_rows(r, r.randrange(1, 25))
        try:
            checks.case(rows, slow=i%10==0, ref=i%13==0, unrestricted=len(rows)<=6)
        except Exception:
            print('Failing random case', i, rows)
            raise
    checks.kv(r, args.kv)
    print('Checks', dict(checks.counts))
    print('Maximum observed ALG / OPT among exactly solved additive inputs',checks.worst)
    print('Example',checks.example)
    print('Maximum observed ALG / certified dual among additive inputs',checks.max_certificate)
    print('PASS')


if __name__ == '__main__':
    main()
