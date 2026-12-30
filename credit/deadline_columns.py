"""Independent deadline-pool checker using exact rational arithmetic.

Run with Python >=3.10 and assertions enabled. A row is the current weight
vector of all record versions seen so far. Appending coordinates represents
arrivals. No imports from the scheduler, DP or physical-engine code.
"""
from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from random import Random


def weight(ids, row):
    return sum((row[x] for x in ids), Q())


def join(blocks):
    result = set()
    for block in blocks:
        assert result.isdisjoint(block)
        result.update(block)
    return frozenset(result)


@dataclass(frozen=True, slots=True)
class Raw:
    seq: int
    oldest: int
    ids: frozenset
    nominal: Q
    positive: frozenset
    issued: Q
    pay: Q
    end: Q


@dataclass(frozen=True, slots=True)
class File:
    ids: frozenset
    nominal: Q
    end: Q
    raw: tuple

    @classmethod
    def merge(cls, xs):
        return cls(join(x.ids for x in xs), sum(x.nominal for x in xs),
                   max(x.end for x in xs), tuple(a for x in xs for a in x.raw))


@dataclass(slots=True)
class Pool:
    owner: Raw
    files: list


class Audit:
    def __init__(self, fixed):
        self.fixed = fixed
        self.h, self.l = Q(7, 10), Q(1)
        self.c = 2 + self.l / self.h + 2 * self.h + 2 * self.l
        self.density = self.c / self.l
        self.constant = self.c
        assert self.density <= self.constant
        self.t = Q()
        self.rows = []
        self.y = []
        self.born = []
        self.seq = 0
        self.cut = []
        self.row = ()
        self.pools = []
        self.events = []
        self.archive = frozenset()
        self.zero_sessions = []
        self.zero_paid = Q()
        self.cover = frozenset()
        self.birth_mass = self.emitted = self.debit = self.physical = Q()
        self.zreads = 0
        self.count = Counter()
        self.margin = Q()

    def due(self, p):
        return (p.owner.end <= self.t or
                self.h * sum(f.nominal for f in p.files if f.end <= self.t)
                >= p.owner.end - p.owner.issued)

    def compress(self, owner, files):
        """The checked schedule never splits a file, including after drops."""
        pieces = sorted(files, key=lambda x: (x.end, min(x.ids)))
        span = owner.end - owner.issued
        k, used = 0, Q()
        while k < len(pieces) and self.h * (used + pieces[k].nominal) < span:
            used += pieces[k].nominal
            k += 1
        if k >= 2:
            self.count['prepack'] += 1
            pieces = [File.merge(pieces[:k]), *pieces[k:]]
        if len(pieces) > 1:
            assert self.h * (pieces[0].nominal + pieces[1].nominal) >= span
        assert max(f.end for f in pieces) == owner.end
        return Pool(owner, pieces)

    def activate(self, fresh=frozenset()):
        unripe, waiting = [], []
        selected = [fresh]
        candidates = set(fresh)
        prior = Q()  # intentionally excludes the new batch
        for p in self.pools:
            if not self.due(p):
                waiting.append(p)
                continue
            rem = []
            for f in p.files:
                if f.end <= self.t:
                    selected.append(f.ids)
                    prior += f.nominal
                    for retired in f.raw:
                        candidates.update(retired.positive)
                    assert all(a.end <= self.t for a in f.raw)
                else:
                    rem.append(f)
            if rem:
                assert p.owner.end > self.t
                unripe.append((p.owner, rem))
        ids = join(selected)
        assert ids
        self.pools = waiting
        w = weight(ids, self.row)
        assert w <= prior + weight(fresh, self.row)
        self.debit += prior - w
        if not w:
            self.count['zero_issue'] += 1
            if not self.archive:
                self.count['archive_start'] += 1
                x = min(candidates)
                wait = self.t + self.h * prior
                assert all(self.cut[x] > old.seq or old.end <= wait for old in self.events)
                self.zero_sessions.append([x, wait, None])
            self.archive = join((self.archive, ids))
            for owner, rem in unripe:
                self.count['zero_remnant'] += 1
                self.pools.append(self.compress(owner, rem))
            return
        if self.archive:
            self.count['archive_absorbed'] += 1
            self.zero_sessions[-1][2] = self.t
            ids = join((ids, self.archive))
            self.archive = frozenset()
        self.seq += 1
        pay = self.t + self.h * prior
        positive = frozenset(x for x in ids if self.row[x])
        a = Raw(self.seq, min(self.cut[x] for x in positive), ids, w, positive,
                self.t, pay, pay + self.l * w)
        # Stronger than merely probing simultaneous service at sampled ticks.
        for old in self.events:
            if a.oldest <= old.seq:
                assert old.end <= a.pay, (old, a)
            if not old.ids.isdisjoint(ids):
                assert old.end <= self.t
        self.events.append(a)
        self.emitted += w
        self.count['issue'] += 1
        keep, attached = [], [File(ids, w, a.end, (a,))]
        for u, rem in unripe:
            assert u.end <= a.pay
            attached.extend(rem)
        for p in self.pools:
            if p.owner.end <= a.end:
                attached.extend(p.files)
            else:
                keep.append(p)
        self.pools = keep + [self.compress(a, attached)]

    def stabilize(self, fresh=frozenset()):
        if fresh:
            self.activate(fresh)
        turns = 0
        while any(self.due(p) for p in self.pools):
            turns += 1
            self.activate()
        if turns > 1:
            self.count['same_instant_repeat'] += 1
        universe = join([self.archive, *(f.ids for p in self.pools for f in p.files)])
        assert universe == frozenset(range(len(self.row)))
        assert weight(self.archive, self.row) == 0
        for p in self.pools:
            assert p.owner.end > self.t
            assert sum(f.end <= self.t for f in p.files) <= 1
            assert len(p.files) <= 2 * sum(
                a.end > self.t for f in p.files for a in f.raw)
            for f in p.files:
                assert f.ids == join(a.ids for a in f.raw)
                assert f.nominal == sum(a.nominal for a in f.raw)
                assert f.end == max(a.end for a in f.raw)
        outstanding = sum(f.nominal for p in self.pools for f in p.files)
        assert outstanding + self.debit == 0

    def step(self, row):
        row = tuple(map(Q, row))
        t = len(self.rows)
        assert self.t == t
        assert len(row) >= len(self.row) and all(v >= 0 for v in row)
        if self.fixed:
            assert row[:len(self.row)] == self.row
        else:
            assert all(a >= b for a, b in zip(self.row, row))
        fresh = frozenset(range(len(self.row), len(row)))
        self.seq += 1
        self.cut.extend([self.seq] * len(fresh))
        self.born.extend([t] * len(fresh))
        self.birth_mass += weight(fresh, row)
        self.rows.append(row)
        self.row = row
        self.stabilize(fresh)
        while self.pools:
            next_event = min(f.end for p in self.pools for f in p.files if f.end > self.t)
            if next_event > t + 1:
                break
            self.t = next_event
            self.stabilize()
        self.t = Q(t + 1)
        cover = frozenset(f.ids for p in self.pools for f in p.files)
        self.physical += len(cover) + sum(weight(ids, row) for ids in cover - self.cover)
        self.zreads += bool(self.archive)
        self.cover = cover
        # Integer-query final schedule is independently repriced via cover differences.
        charges = [Q()] * len(row)
        for a in self.events:
            length = min(self.t, a.end) - max(t, a.pay)
            if length > 0:
                for x in a.ids:
                    charges[x] += self.density * row[x] * length / a.nominal
        for x, begin, end in self.zero_sessions:
            upper = self.t if end is None else min(self.t, end)
            length = max(0, upper - max(begin, t))
            if length:
                self.zero_paid += length
                charges[x] += length
        self.y.append(charges)
        self.check_columns()
        assert self.c * self.emitted <= self.c * self.birth_mass + sum(map(sum, self.y)) - self.zero_paid
        billed = self.c * self.emitted + (1 + 2 * self.h) * self.debit
        assert self.physical + self.zreads <= billed + self.zero_paid
        assert billed <= self.c * self.emitted
        self.count['prefixes'] += 1

    def check_columns(self):
        """Check every subset-column bound by taking its maximal positive part.

        This is independent of OPT. The continuously moving endpoint of each
        archive is included in the positive-part test, with no extra read slack.
        """
        paid = [Q()] * len(self.row)
        for a in range(len(self.rows) - 1, -1, -1):
            excess = Q()
            for x, v in enumerate(self.rows[a]):
                paid[x] += self.y[a][x]
                allowance = self.c * v if self.born[x] < a else Q()
                excess += max(0, paid[x] - allowance)
            rhs = self.density * (len(self.rows) - a)
            assert excess <= rhs, (self.rows, a, excess, rhs)
            self.margin = max(self.margin, excess / rhs)
            self.count['columns'] += 1


def fixed_rows(xs):
    row = ()
    for x in xs:
        if x is not None:
            row += (x,)
        yield row


def random_rows(rng, n, drops):
    row = []
    scales = (0, Q(1, 3), Q(2, 5), 1, 1, 2, 3, 5, 9, 16, 32)
    for _ in range(n):
        if drops:
            for i, v in enumerate(row):
                if v and rng.random() < .12:
                    row[i] = rng.choice((0, 0, 0, Q(1, 2), Q(2, 3))) * v
        for _ in range(rng.choice((0, 0, 1, 1, 1, 2, 3))):
            row.append(rng.choice(scales))
        yield tuple(row)


def main():
    p = ArgumentParser()
    p.add_argument('--seed', type=int, default=783317)
    p.add_argument('--depth', type=int, default=5)
    p.add_argument('--random', type=int, default=250)
    args = p.parse_args()
    assert __debug__
    print('arguments', vars(args), flush=True)
    rng = Random(args.seed)
    stats, ratio = Counter(), Q()

    def run(rows, fixed):
        nonlocal ratio
        s = Audit(fixed)
        for row in rows:
            s.step(row)
        stats.update(s.count)
        stats['fixed' if fixed else 'declining'] += 1
        ratio = max(ratio, s.margin)
        return s

    # The old atom expires at 8. The next owner has threshold 20/7 and
    # expires later. Releasing weight 8 now yields zero actual mass.
    rem = run([(8,)] * 7 + [(0, 2), (0, 2), (0, 0)], False)
    assert rem.count['zero_remnant'] >= 1
    for xs in product((None, 0, Q(1, 3), 1, 3, 9), repeat=args.depth):
        run(fixed_rows(xs), True)
    print('fixed enumeration', dict(sorted(stats.items())), flush=True)
    for i in range(args.random):
        run(random_rows(rng, rng.randrange(5, 21), i % 4 != 0), i % 4 == 0)
    print('totals', dict(sorted(stats.items())))
    print('max normalized positive-part column', str(ratio), float(ratio))
    print('PASSED')


if __name__ == '__main__':
    main()
