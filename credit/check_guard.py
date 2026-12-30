"""Independent full-history reference and tiny arbitrary-overlap optimum for Guard.

The reference stores every historical version, uses rational coordinates and
flat sorted arrays, and reconstructs logical projection images. It does not
use the controller's linked lists, heap, stack or descriptor predicates.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
import argparse
import json
import random
import sys

sys.dont_write_bytecode = True
from guard import Guard, _walk


@dataclass(frozen=True)
class Whole:
    token: int
    labels: frozenset[int]
    mass: Fraction
    end: Fraction

    def key(self):
        return (self.end, self.token)


@dataclass(frozen=True)
class Group:
    token: int
    base: frozenset[int]
    prefix: frozenset[int]
    g: Fraction
    p: Fraction
    end: Fraction
    outer: tuple[Whole, ...]

    def main(self):
        return Whole(self.token, self.base | self.prefix, self.g + self.p, self.end)

    def files(self):
        return (self.main(),) + self.outer

    def due(self):
        return min(f.end for f in self.files())


def union(seq):
    return frozenset().union(*tuple(seq))


def keep(pool, live):
    if not any(f.labels & live for f in pool.files()):
        return None
    outer = tuple(f for j, f in enumerate(pool.outer) if not j or f.labels & live)
    return Group(pool.token, pool.base, pool.prefix, pool.g, pool.p, pool.end, outer)


def sweep(groups, live):
    return [g for p in groups if (g := keep(p, live)) is not None]


class FullReference:
    def __init__(self, skip):
        self.history = []
        self.q = {}
        self.groups = []
        self.images = {}
        self.physical = {}
        self.serial = 1
        self.skip = skip

    def event(self, when, fresh):
        groups = self.groups
        old = {f.labels: f.token for p in groups for f in p.files()}
        fired = [p for p in groups if p.due() == when]
        assert all(p.due() >= when for p in groups)
        inherited = [p for p in fired if p.end > when]
        base = fresh | union(p.main().labels for p in fired)
        base |= union(f.labels for p in fired for f in p.outer if f.end <= when)
        released = base - union(p.base for p in inherited)
        w = sum((self.q.get(x, 0) for x in released), Fraction())
        end = max([when] + [p.end for p in fired]) + w
        g = sum((p.g for p in inherited), w)
        assert g > 0
        candidates = [f for p in fired for f in p.outer if f.end > when]
        candidates += [f for p in groups if p.due() > when and p.end <= end for f in p.files()]
        candidates.sort(key=Whole.key)
        j, extra = 0, Fraction()
        while j < len(candidates) and extra + candidates[j].mass < g:
            extra += candidates[j].mass
            j += 1
        prefix = union(f.labels for f in candidates[:j])
        previous = old.get(base | prefix)
        if previous is None:
            previous, self.serial = self.serial, self.serial+1
        self.groups = [p for p in groups if p.end > end]
        self.groups.append(Group(previous, base, prefix, g, extra, end, tuple(candidates[j:])))

    def advance(self, i, batch, answer):
        start = len(self.history)
        self.history.extend(batch)
        latest = {}
        for x, (key, stamp) in enumerate(self.history):
            latest[key] = max((stamp,x),latest.get(key,(stamp,x)))
        live = frozenset(x for _, x in latest.values())
        d = 1 << (10*(len(live)+1)*(i+1)*(i+2)).bit_length()
        q = {x: Fraction(answer(x,d)+1, d) for x in live}
        self.q = {x: min(q[x], self.q.get(x, q[x])) for x in live}
        self.groups = sweep(self.groups, live)
        fresh = frozenset(x for x in live if x >= start)
        if fresh:
            self.event(Fraction(i), fresh)
        while self.groups:
            t = min(p.due() for p in self.groups)
            if t >= i+1:
                break
            if self.skip:
                p = min(self.groups, key=Group.due)
                stop = min([Fraction(i+1)] + [z.due() for z in self.groups if z is not p])
                if not p.outer and t < stop:
                    whole = p.main().labels
                    w = sum((self.q.get(x,0) for x in whole), Fraction())
                    count = ceil((stop-t)/w) - 1
                    if count:
                        self.groups.remove(p)
                        self.groups.append(Group(p.token,whole,frozenset(),w,Fraction(),
                                                 t+count*w,()))
                        continue
            self.event(t, frozenset())
        self.groups = sweep(self.groups, live)
        return d, live, fresh

    def physical_step(self, i, live, fresh, fee):
        images, physical = {}, {}
        active, writes = [], []
        read = paid = 0
        for p in self.groups:
            for f in p.files():
                if f.labels in self.images:
                    g = self.images[f.labels]
                else:
                    keys = {self.history[x][0] for x in f.labels & live}
                    g = frozenset(x for x, (key, _) in enumerate(self.history) if key in keys)
                images[f.labels] = g
                if not g & live:
                    continue
                newest = {}
                for x in g:
                    key, stamp = self.history[x]
                    newest[key] = max((stamp,x),newest.get(key,(stamp,x)))
                rows = frozenset(x for _,x in newest.values())
                assert rows & live == f.labels & live
                if g in self.physical:
                    handle, prev, size = self.physical[g]
                    assert rows == prev
                else:
                    handle = f.token
                    used = []
                    for old, prior, old_size in self.physical.values():
                        if prior & rows:
                            used.append(old)
                            read += old_size
                    writes.append((handle,tuple(sorted(used)),bool(rows & fresh),rows))
                    size = fee(i,rows)
                    paid += size
                active.append((handle,len(rows),size,rows & live))
                assert g not in physical
                physical[g] = (handle,rows,size)
        retired = sorted(self.physical[g][0] for g in self.physical.keys()-physical.keys())
        assert union(physical.keys()) == frozenset(range(len(self.history)))
        self.images, self.physical = images, physical
        return sorted(active), sorted(writes), retired, read, paid

    def hidden(self, live):
        return sorted((p.token,p.base & live,p.prefix & live,p.g,p.p,p.end,
                       sorted((f.token,f.labels & live,f.mass,f.end) for f in p.outer))
                      for p in self.groups)


def hidden(c):
    d = c.den
    return sorted((p.token,frozenset(p.base.rows()),frozenset(p.prefix.rows()),
                   Fraction(p.g,d),Fraction(p.p,d),Fraction(p.end,d),
                   sorted((f.token,frozenset(f.rows.rows()),Fraction(f.mass,d),Fraction(f.end,d))
                          for f in _walk(p.outer))) for p in c.pools)


def physical(actual):
    return (sorted((t.file.handle,t.file.rows,t.file.paid,frozenset(t.heads)) for t in actual.current),
            sorted((w.handle,w.inputs,w.use_batch,frozenset(w.rows)) for w in actual.writes),
            sorted(actual.retired),actual.input_blocks,actual.output_blocks)


@lru_cache(maxsize=8)
def patterns(k):
    """All overlapping families on k current records, including redundant covers."""
    assert k <= 3
    files = tuple(frozenset(x for x in range(k) if mask >> x & 1)
                  for mask in range(1,1 << k))
    result = []
    for keep_mask in range(1 << len(files)):
        c = [f for j,f in enumerate(files) if keep_mask >> j & 1]
        if len(union(c)) == k:
            result.append(c)
    return result


def offline(dp, heads, value):
    """Even the comparison path can forget all now-stale rows for free."""
    v = tuple(heads)
    # Compress the active sets on entry. Identical projections are interchangeable.
    before = {}
    for c, score in dp.items():
        residual = frozenset(f & heads for f in c if f & heads)
        if residual not in before or score < before[residual]:
            before[residual] = score
    after = {}
    charges = {}
    for pattern in patterns(len(v)):
        current = frozenset(frozenset(v[j] for j in f) for f in pattern)
        for g in current:
            if g not in charges:
                charges[g] = value(g)
        after[current] = min(cost + len(current) + sum(charges[g] for g in current-old)
                             for old,cost in before.items())
    return after


def experiment(n, seed, opt):
    rng = random.Random(seed)
    counts = Counter()
    witnesses = {}
    highest = [Fraction(),Fraction()]
    for trial in range(n):
        tiny = trial < opt
        direct = trial % 4 == 3
        k = rng.randint(1,3 if tiny else 14)
        steps = rng.randint(3,9) if tiny else rng.randint(8,35)
        c, f = Guard(), FullReference(not direct)
        price = {}
        dp = {frozenset(): Fraction()}
        dpb = {frozenset(): 0}
        write_actual = Fraction()
        trace = []
        for i in range(steps):
            batch = [(rng.randrange(k), i*100+j) for j in range(rng.choice((0,0,1,1,1,2,2,3,5)))]
            rng.shuffle(batch)
            for j in range(len(batch)):
                price[len(price)] = rng.choice((0,1,2,3,7,10,22,100,10**9))
            if not direct:
                for x in price:
                    if rng.randrange(15) == 0:
                        price[x] //= 2
            raw = {x: Fraction(v,3) + (Fraction(1,4) if direct else 0) for x,v in price.items()}
            bias = {x:rng.choice((-1,0,1)) for x in price}

            def quote(x,d):
                return max(0,(floor if bias[x]<=0 else ceil)(d*raw[x]) +
                           (bias[x] if (d*raw[x]).denominator == 1 else 0))

            def blocks(t,rows):
                return max(1,ceil(sum(raw[x] for x in rows)))

            queries = []

            def answer(t, head, d):
                queries.append(head.version)
                return quote(head.version,d)

            trace.append((batch,price.copy(),bias))
            try:
                actual = c.advance(batch,answer,blocks)
                d, live, fresh = f.advance(i,batch,quote)
                assert d == actual.denominator
                assert sorted(queries) == sorted(live)
                assert all(Fraction(v,d) == f.q[x] for x,v in c.prices.items())
                assert hidden(c) == f.hidden(live)
                expected = f.physical_step(i,live,fresh,blocks)
                assert physical(actual) == expected, (physical(actual),expected)
                counts['frames'] += 1
                counts['direct_frames'] += int(direct)
                counts['max_live_keys'] = max(counts['max_live_keys'],len(live))
                counts['max_virtual_per_step'] = max(counts['max_virtual_per_step'],len(tuple(c.layout())))
                write_actual += sum(raw[x] for w in actual.writes for x in w.rows)
                if tiny:
                    dp = offline(dp, live, lambda g: sum(raw[x] for x in g))
                    dpb = offline(dpb, live, lambda g: blocks(i,g))
                    best, bestb = min(dp.values()), min(dpb.values())
                    actual_true = write_actual + c.stats.probes
                    actual_block = c.stats.output_blocks + c.stats.input_blocks + c.stats.probes
                    assert actual_true <= 5*best
                    assert actual_block <= 11*bestb
                    assert c.stats.probes <= bestb
                    if best:
                        highest[0] = max(highest[0],actual_true/best)
                        highest[1] = max(highest[1],Fraction(actual_block,bestb))
                    counts['optimum_prefixes'] += 1
            except Exception:
                print('failed',trial,i,'trace',trace)
                raise
        counts['traces'] += 1
        for name in ('queries','skipped','multiple','events','dropped','guards_seen',
                     'input_blocks','output_blocks','probes','inherit_empty','relabelled'):
            v = getattr(c.stats,name)
            counts[name] += v
            if name in ('inherit_empty','relabelled','guards_seen') and v and name not in witnesses:
                witnesses[name] = trial

    # Old key versions have larger prices and decreasing deadlines. Without
    # whole-pool pruning this can leave one virtual file per historical step.
    c = Guard()
    horizon = 10000
    for i in range(horizon):
        result = c.advance(((1,i),),lambda t,x,d: (4*horizon-2*t)*d-1)
        assert len(c.pools) == len(c.book) == len(c.origin) == len(c.prices) == 1
        assert c.stats.peak_virtual == 1 and not result.input_blocks
    assert c.stats.dropped == horizon-1 and c.stats.queries == horizon
    report = dict(seed=seed,traces=n,optimal_traces=opt,counts=counts,witnesses=witnesses,
                  largest_observed_ratio=[str(x) for x in highest],
                  long_one_key=dict(steps=horizon,peak_virtual=1,dropped=c.stats.dropped))
    Path(__file__).with_name('guard_check.json').write_text(json.dumps(report,indent=2)+'\n',
                                                           encoding='utf-8')
    print(json.dumps(report))


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed',type=int,default=20261231)
    p.add_argument('--traces',type=int,default=500)
    p.add_argument('--opt',type=int,default=45)
    opts = p.parse_args()
    experiment(opts.traces,opts.seed,opts.opt)
