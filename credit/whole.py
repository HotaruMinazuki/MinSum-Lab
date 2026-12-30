"""Independent whole-file deadline audit.

Uses only frame accounting and elementary immutable containers from five.py.
The schedule, trigger, base construction, flow and continuous-service checks
below are specific to whole-file merges. Requires assertions enabled.
"""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from random import Random
if __package__:
    from .five import Atom, File, Five, disjoint, fixed_rows, mass, random_rows
else:
    from five import Atom, File, Five, disjoint, fixed_rows, mass, random_rows


@dataclass(slots=True)
class WholePool:
    owner: Atom
    limit: Q
    base: File
    prefix: File | None
    main: File
    external: list

    @property
    def trigger(self):
        return self.external[0].end if self.external else self.owner.end


def with_zeros(active, extra):
    ids = disjoint((active.active, extra))
    return File(ids, ids, active.nominal, active.end, active.raw)


def continuously_supported(atoms, start, stop):
    """Exact interval union. Zero actual weights still have service slots."""
    reached = start
    for a in sorted(atoms, key=lambda x: x.pay):
        if a.pay > reached:
            break
        reached = max(reached, a.end)
    return reached >= stop


class Whole(Five):
    def __init__(self, left=True):
        super().__init__()
        self.left = left

    def repack_whole(self, a, limit, base, outside):
        assert a.end > self.t
        assert a.duration <= limit and base.nominal == limit
        assert base.end == a.end and a in base.raw
        outside = sorted(outside, key=lambda f: (f.end, min(f.active)))
        assert all(self.t < f.end <= a.end for f in outside)
        k, used = 0, Q()
        while k < len(outside) and used + outside[k].nominal < limit:
            used += outside[k].nominal
            k += 1
        if k < len(outside):
            assert used + outside[k].nominal >= limit
        head = File.logical_union(outside[:k]) if k else None
        main = File.logical_union([base, *outside[:k]])
        self.built_meter += mass(main.cover, self.row)
        assert mass(main.cover, self.row) <= base.nominal + used <= 2*limit
        self.stats['prepack'] += bool(k)
        return WholePool(a, limit, base, head, main, outside[k:])

    def snapshot(self):
        return [f.cover for f in self.files()] + ([self.zero] if self.zero else [])

    def check_state(self):
        files = self.files()
        assert disjoint(self.snapshot()) == frozenset(range(len(self.row)))
        assert mass(self.zero, self.row) == 0
        for p in self.pools:
            assert p.trigger > self.t
            assert p.base.end == p.main.end == p.owner.end
            assert p.base.nominal == p.limit and p.owner.duration <= p.limit
            assert continuously_supported(p.base.raw, self.t, p.owner.end)
            assert all(f.end <= p.owner.end for f in p.external)
        for f in files:
            assert f.active == f.cover
            assert f.nominal == sum(a.w for a in f.raw)
            assert f.end == max(a.end for a in f.raw) > self.t
            assert mass(f.active, self.row) <= f.nominal
            assert all(a.positive <= f.active for a in f.raw)
            assert continuously_supported(f.raw, self.t, f.end)
        assert self.issued == self.retired + sum(f.nominal for f in files)
        assert self.built_meter <= 2*self.issued + 2*self.retired
        assert self.waits == 0

    def activate(self, fresh=frozenset()):
        old_files = self.snapshot()
        whole, released, carry, untouched = [], [], [], []
        for p in self.pools:
            if p.trigger > self.t:
                untouched.append(p)
                continue
            self.stats['trigger'] += 1
            matured = [f for f in p.external if f.end <= self.t]
            remaining = [f for f in p.external if f.end > self.t]
            whole.extend(matured)
            if p.owner.end <= self.t:
                assert not remaining
                whole.append(p.main)
                continue
            assert matured
            self.stats['early'] += 1
            selected = sum(f.nominal for f in matured)
            if p.prefix:
                assert p.prefix.end <= self.t
                released.append(p.prefix)
                selected += p.prefix.nominal
                self.stats['peel'] += 1
            assert p.base.nominal == p.limit <= selected
            carry.append((p, remaining))
        consumed = whole + released
        assert fresh or consumed
        assert all(f.end <= self.t for f in consumed)
        self.pools = untouched
        m = sum((f.nominal for f in consumed), Q())
        self.retired += m
        v = max((p.owner.end - self.t for p, _ in carry), default=Q())
        assert 0 <= v <= m
        free = disjoint((fresh, *(f.active for f in whole)))
        ids = disjoint((free, *(f.active for f in released)))
        positive = frozenset(x for x in ids if self.row[x])
        w = mass(positive, self.row)
        before = self.built_meter

        h = sum((p.base.nominal for p, _ in carry), Q())
        g = h+w
        assert 0 <= v <= h <= m
        if g:
            adopted = [p.base for p, _ in carry]
            material = disjoint((ids, self.absorb_zero()))
            if w:
                self.clock += 1
                a = Atom(self.clock, min(self.cut[x] for x in positive), positive, w,
                         self.t, self.t + v, self.t + v + w)
                for old in self.events:
                    if a.oldest <= old.seq:
                        assert old.end <= a.pay
                    if not a.positive.isdisjoint(old.positive):
                        assert old.end <= self.t
                self.events.append(a)
                self.issued += w
                self.stats['positive'] += 1
                self.stats['strict_wait_saving'] += v < m
                self.stats['multiple_inherited_atoms'] += sum(len(p.base.raw) for p, _ in carry) > 1
                base = File.logical_union([File.owner(a, material), *adopted])
            else:
                self.stats['zero_residue'] += 1
                assert carry and v > 0
                a = max((p.owner for p, _ in carry), key=lambda x: x.end)
                base = with_zeros(File.logical_union(adopted), material)
            assert base.nominal == g
            assert base.end == self.t + v + w
            outside = [f for _, fs in carry for f in fs]
            keep = []
            for p in untouched:
                if p.owner.end <= a.end:
                    outside.extend([p.main, *p.external])
                    self.stats['takeover'] += 1
                    self.stats['frozen_mature_prefix'] += bool(p.prefix and p.prefix.end <= self.t)
                else:
                    keep.append(p)
            new = self.repack_whole(a, g, base, outside)
            self.pools = keep + [new]
            assert self.built_meter - before <= 2*g
        else:
            assert v == 0
            if not self.zero:
                candidates = set(fresh)
                for f in consumed:
                    for ex in f.raw:
                        candidates.update(ex.positive)
                x = min(fresh or candidates)
                assert self.row[x] == 0
                assert all(self.cut[x] > old.seq or old.end <= self.t for old in self.events)
                self.zero_periods.append([x, self.t, None])
                self.stats['zero_start'] += 1
            self.zero = disjoint((self.zero, ids))

        new_files = self.snapshot()
        # Exact union-only property, including every microstep and zero repair.
        for f in old_files + ([fresh] if fresh else []):
            assert sum(f <= g for g in new_files) == 1
        if not fresh:
            assert len(new_files) <= len(old_files)
        self.check_state()


def mask_covers(rows, left=True):
    """Yield positive integer bit-mask components. Bit zero is record zero.

    Each row gives current weights of all versions observed so far. New
    versions append coordinates. By default events coincident with arrivals
    are resolved in one activation after applying that step's weight drops.
    """
    sim = Whole(left=left)
    for row in rows:
        cover = sim.next(row)
        yield frozenset(sum(1 << x for x in block) for block in cover)


def main():
    p = ArgumentParser()
    p.add_argument('--seed', type=int, default=355197)
    p.add_argument('--depth', type=int, default=5)
    p.add_argument('--random', type=int, default=2000)
    p.add_argument('--right', action='store_true')
    opts = p.parse_args()
    assert __debug__
    print('arguments', vars(opts), flush=True)
    rng, stats, peak = Random(opts.seed), Counter(), Q()

    def run(rows, kind):
        nonlocal peak
        sim = Whole(left=not opts.right)
        for row in rows:
            sim.next(row)
        stats.update(sim.stats)
        stats[kind] += 1
        peak = max(peak, sim.peak_column)
        return sim

    z = run([(8,)]*7 + [(0, 2), (0, 2), (0, 0)], 'targeted')
    assert z.stats['zero_residue']
    r = run(fixed_rows([5,3,2,5,None]), 'targeted')
    assert r.stats['peel'] and not r.stats['genuine_overlap']
    for xs in product((None, 0, Q(1, 3), 1, 3, 9), repeat=opts.depth):
        run(fixed_rows(xs), 'fixed')
    print('fixed enumeration', dict(sorted(stats.items())), flush=True)
    for i in range(opts.random):
        run(random_rows(rng, rng.randrange(5, 25), i % 4 != 0),
            'declining' if i % 4 != 0 else 'fixed')
    assert stats['genuine_overlap'] == 0
    print('totals', dict(sorted(stats.items())))
    print('max normalized positive-part column', str(peak), float(peak))
    print('PASSED')


if __name__ == '__main__':
    main()
