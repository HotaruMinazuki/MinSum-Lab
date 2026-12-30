"""Five-competitive two-part pools. Exact finite-prefix and column checks.

A frame contains the nonincreasing current weights of the version universe.
New versions append coordinates. Each next() call uses only its current frame.
No imports from other files. Use Python >=3.10 with assertions enabled.
"""
from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from random import Random


def mass(ids, row):
    return sum((row[x] for x in ids), Q())


def disjoint(blocks):
    ans = set()
    for block in blocks:
        assert ans.isdisjoint(block)
        ans.update(block)
    return frozenset(ans)


@dataclass(frozen=True, slots=True)
class Atom:
    seq: int
    oldest: int
    positive: frozenset
    w: Q
    s: Q
    pay: Q
    end: Q

    @property
    def duration(self):
        return self.end - self.s


@dataclass(frozen=True, slots=True)
class File:
    """active is the assigned payload; cover is the immutable physical set."""
    active: frozenset
    cover: frozenset
    nominal: Q
    end: Q
    raw: tuple

    @classmethod
    def owner(cls, a, active, cover=None):
        assert a.positive <= active
        return cls(active, active if cover is None else cover, a.w, a.end, (a,))

    @classmethod
    def logical_union(cls, blocks):
        ids = disjoint(f.active for f in blocks)
        return cls(ids, ids, sum(f.nominal for f in blocks), max(f.end for f in blocks),
                   tuple(a for f in blocks for a in f.raw))


@dataclass(slots=True)
class Pool:
    main: File
    core_ids: frozenset
    prefix: File | None
    external: list

    @property
    def owner(self):
        return self.main.raw[0]

    @property
    def trigger(self):
        if self.external:
            return self.external[0].end
        return self.owner.end


class Five:
    left = False

    def __init__(self):
        self.t = Q()
        self.rows, self.y, self.birth, self.cut = [], [], [], []
        self.clock = 0
        self.row = ()
        self.pools = []
        self.events = []
        self.zero = frozenset()
        self.zero_periods = []
        self.prev = frozenset()
        self.source = self.issued = self.retired = self.zero_paid = Q()
        self.build = self.actual = self.built_meter = self.slots = self.waits = Q()
        self.peak_column = Q()
        self.stats = Counter()

    def files(self):
        return [f for p in self.pools for f in [p.main, *p.external]]

    def repack(self, core, old, extra=frozenset()):
        """One paid file. Only its current pool sees the owner/prefix split."""
        a, = core.raw
        assert a.end > self.t
        old = sorted(old, key=lambda x: (x.end, min(x.active)))
        assert all(self.t < f.end <= a.end for f in old)
        k, used = 0, Q()
        while k < len(old) and used + old[k].nominal < a.duration:
            used += old[k].nominal
            k += 1
        if k < len(old):
            assert old[k].nominal + used >= a.duration
        head = File.logical_union(old[:k]) if k else None
        active = disjoint((core.active, extra))
        owner = File.owner(a, active)
        main = File.logical_union([owner, *old[:k]])
        self.built_meter += mass(main.active, self.row)
        assert mass(main.active, self.row) <= a.w + used
        self.stats['prepack'] += bool(head)
        return Pool(main, active, head, old[k:])

    def absorb_zero(self):
        extra = self.zero
        if extra:
            self.stats['zero_close'] += 1
            self.zero_periods[-1][2] = self.t
            self.zero = frozenset()
        return extra

    def check_state(self):
        files = self.files()
        universe = disjoint((self.zero, *(f.active for f in files)))
        assert universe == frozenset(range(len(self.row)))
        assert mass(self.zero, self.row) == 0
        assert all(p.trigger > self.t and p.owner.end == p.main.end for p in self.pools)
        assert len({f.cover for f in files}) == len(files)
        for f in files:
            assert f.active <= f.cover <= universe
            assert f.nominal == sum(a.w for a in f.raw)
            assert f.end == max(a.end for a in f.raw) > self.t
            assert mass(f.active, self.row) <= f.nominal
            assert all(a.positive <= f.active for a in f.raw)
        assert self.issued == self.retired + sum(f.nominal for f in files)
        assert self.built_meter + self.slots + self.waits <= 3 * self.issued + 2 * self.retired

    def activate(self, fresh=frozenset()):
        old_n = len(self.files()) + bool(self.zero)
        consumed, remnants, later = [], [], []
        for p in self.pools:
            if p.trigger > self.t:
                later.append(p)
                continue
            self.stats['trigger'] += 1
            matured = [f for f in p.external if f.end <= self.t]
            remaining = [f for f in p.external if f.end > self.t]
            if p.owner.end <= self.t:
                assert not remaining
                consumed.extend([p.main, *matured])
                continue
            assert matured
            self.stats['overload'] += 1
            released = list(matured)
            if p.prefix:
                assert p.prefix.end <= self.t
                released.append(p.prefix)
                self.stats['partial'] += 1
            assert sum(f.nominal for f in released) >= p.owner.duration
            consumed.extend(released)
            # Peel only the active assignment. The cover is not rewritten.
            left = File.owner(p.owner, p.core_ids, p.main.cover)
            remnants.append((left, remaining))

        assert all(f.end <= self.t for f in consumed)
        assert fresh or consumed
        m = sum((f.nominal for f in consumed), Q())
        self.retired += m
        ids = disjoint((fresh, *(f.active for f in consumed)))
        positive = frozenset(x for x in ids if self.row[x])
        w = mass(positive, self.row)
        assert w <= m + mass(fresh, self.row)
        self.pools = later
        before = self.built_meter

        if w:
            self.clock += 1
            a = Atom(self.clock, min(self.cut[x] for x in positive), positive, w,
                     self.t, self.t + m, self.t + m + w)
            for p in self.events:
                if a.oldest <= p.seq:
                    assert p.end <= a.pay, (p, a)
                if not positive.isdisjoint(p.positive):
                    assert p.end <= self.t
            self.events.append(a)
            self.stats['positive'] += 1
            self.issued += w
            self.slots += a.duration
            adopted = []
            for left, rest in remnants:
                assert left.end <= a.pay
                adopted.extend([left, *rest])
            keep = []
            for p in later:
                if p.owner.end <= a.end:
                    # A dormant main becomes a single indivisible external file.
                    adopted.extend([p.main, *p.external])
                    self.stats['takeover'] += 1
                    if p.prefix and p.prefix.end <= self.t:
                        self.stats['frozen_mature_prefix'] += 1
                else:
                    keep.append(p)
            new = self.repack(File.owner(a, ids), adopted, self.absorb_zero())
            assert self.built_meter - before + a.duration <= 3*w + 2*m
            self.pools = keep + [new]
        elif remnants:
            # No positive issue. Each remnant's old owner stays in charge.
            self.stats['zero_residue'] += 1
            extra = disjoint((ids, self.absorb_zero()))
            for left, rest in remnants:
                self.pools.append(self.repack(left, rest, extra))
                extra = frozenset()
            assert self.built_meter - before <= 2*m
        else:
            if not self.zero:
                candidates = set(fresh)
                for f in consumed:
                    for ex in f.raw:
                        candidates.update(ex.positive)
                x = min(candidates)
                assert self.row[x] == 0
                assert all(self.cut[x] > p.seq or p.end <= self.t + m for p in self.events)
                self.waits += m
                self.zero_periods.append([x, self.t + m, None])
                self.stats['zero_start'] += 1
            self.zero = disjoint((self.zero, ids))
        if not fresh:
            assert len(self.files()) + bool(self.zero) <= old_n
        self.check_state()

    def next(self, row):
        """Process one observed vector and return the actual overlapping cover."""
        t = len(self.rows)
        assert self.t == t
        row = tuple(map(Q, row))
        assert len(row) >= len(self.row) and all(x >= 0 for x in row)
        assert all(x >= y for x, y in zip(self.row, row))
        fresh = frozenset(range(len(self.row), len(row)))
        self.clock += 1
        self.cut.extend([self.clock] * len(fresh))
        self.birth.extend([t] * len(fresh))
        self.source += mass(fresh, row)
        self.row = row
        self.rows.append(row)
        if fresh or (self.left and any(p.trigger <= self.t for p in self.pools)):
            self.activate(fresh)
        while self.pools:
            e = min(p.trigger for p in self.pools)
            if e > t + 1 or (self.left and e == t + 1):
                break
            assert e > self.t
            self.t = e
            self.activate()
        self.check_state()
        self.t = Q(t+1)
        active = self.files()
        cover = frozenset(f.cover for f in active)
        if self.zero:
            cover |= {self.zero}
        assert frozenset().union(*cover) == frozenset(range(len(row)))
        if sum(map(len, cover)) > len(row):
            self.stats['genuine_overlap'] += 1
        self.build += sum(mass(block, row) for block in cover - self.prev)
        self.actual += len(cover) + sum(mass(block, row) for block in cover - self.prev)
        self.prev = cover
        assert self.build <= self.built_meter
        self.pay_and_check(t)
        return cover

    def pay_and_check(self, t):
        row = self.row
        y = [Q()] * len(row)
        for a in self.events:
            overlap = min(self.t, a.end) - max(t, a.pay)
            if overlap > 0:
                for x in a.positive:
                    y[x] += 5 * row[x] * overlap / a.w
        for x, begin, end in self.zero_periods:
            above = self.t if end is None else min(self.t, end)
            dt = max(0, above - max(t, begin))
            self.zero_paid += dt
            y[x] += dt
        self.y.append(y)
        paid = [Q()] * len(row)
        for a in range(t, -1, -1):
            excess = Q()
            for x, v in enumerate(self.rows[a]):
                paid[x] += self.y[a][x]
                allowance = 5 * v if self.birth[x] < a else Q()
                excess += max(0, paid[x] - allowance)
            capacity = 5 * (t + 1 - a)
            assert excess <= capacity, (self.rows, a, excess, capacity)
            self.peak_column = max(self.peak_column, excess / capacity)
            self.stats['intervals'] += 1
        assert 5*self.issued + self.zero_paid <= 5*self.source + sum(map(sum, self.y))
        live = self.issued - self.retired
        assert self.actual + 2*live <= 5*self.issued + self.zero_paid
        self.stats['prefixes'] += 1


def fixed_rows(xs):
    row = ()
    for x in xs:
        if x is not None:
            row += (x,)
        yield row


def random_rows(rng, n, decay):
    row = []
    values = (0, Q(1, 3), Q(2, 5), 1, 1, 2, 3, 5, 9, 16, 32)
    for _ in range(n):
        if decay:
            for i, v in enumerate(row):
                if v and rng.random() < .18:
                    row[i] = rng.choice((0, 0, 0, Q(1, 2), Q(2, 3))) * v
        for _ in range(rng.choice((0, 0, 1, 1, 1, 2, 3))):
            row.append(rng.choice(values))
        yield tuple(row)


def main():
    p = ArgumentParser()
    p.add_argument('--seed', type=int, default=915773)
    p.add_argument('--depth', type=int, default=5)
    p.add_argument('--random', type=int, default=1000)
    args = p.parse_args()
    assert __debug__
    print('arguments', vars(args), flush=True)
    rng, stats, peak = Random(args.seed), Counter(), Q()

    def run(rows, kind):
        nonlocal peak
        sim = Five()
        for row in rows:
            sim.next(row)
        stats.update(sim.stats)
        stats[kind] += 1
        peak = max(peak, sim.peak_column)
        return sim

    # Old weight 8 expires at 8. New core of weight 2 expires at 9.
    # Releasing the old record calls the zero-remnant repair.
    zero = run([(8,)]*7 + [(0, 2), (0, 2), (0, 0)], 'targeted')
    assert zero.stats['zero_residue']
    for xs in product((None, 0, Q(1, 3), 1, 3, 9), repeat=args.depth):
        run(fixed_rows(xs), 'fixed')
    print('fixed enumeration', dict(sorted(stats.items())), flush=True)
    for i in range(args.random):
        run(random_rows(rng, rng.randrange(5, 25), i % 4 != 0),
            'declining' if i % 4 != 0 else 'fixed')
    print('totals', dict(sorted(stats.items())))
    print('max normalized positive-part column', str(peak), float(peak))
    print('PASSED')


if __name__ == '__main__':
    main()
