"""Independent, exact-rational scheduler and checker for the dyadic pool rule.

Input None means no insertion. An integer/Fraction or a tuple denotes a
nonempty batch. Zero-weight records are real versions. No other project file
is imported. Execute under normal Python, with assertions enabled.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil
from typing import Iterable


def dyadic(w: F) -> F:
    if w <= 0:
        raise ValueError("positive weights only")
    x = F(2) ** (w.numerator.bit_length() - w.denominator.bit_length())
    return x if x <= w else x / 2


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def disjoint_union(masks):
    result = 0
    for mask in masks:
        assert not result & mask
        result |= mask
    return result


@dataclass(frozen=True, slots=True)
class Run:
    """Consecutive identical atoms created in an otherwise idle smallest pool."""
    mask: int
    w: F
    scale: F
    first: F
    count: int
    left: int
    right: int

    @property
    def until(self):
        return self.first + 2 * self.count * self.scale

    def service(self, t):
        """Length of the service windows before continuous time t."""
        t = min(max(t, self.first), self.until) - self.first
        k, rest = divmod(t, 2 * self.scale)
        return k * self.scale + max(0, rest - self.scale)


@dataclass(frozen=True, slots=True)
class Piece:
    atoms: tuple[Run, ...]
    mask: int
    w: F
    until: F

    @classmethod
    def make(cls, atoms):
        atoms = tuple(atoms)
        return cls(atoms, disjoint_union(a.mask for a in atoms),
                   sum(a.w for a in atoms), max(a.until for a in atoms))


@dataclass(slots=True)
class Pool:
    owner: Run
    files: list[Piece]


class Scheduler:
    def __init__(self, compress=True, eager_equal=False):
        self.compress = compress
        # Deliberately unsafe alternative for finding the same-scale obstruction.
        self.eager_equal = eager_equal
        self.time = F(0)
        self.clock = 0
        self.pools = {}
        self.runs = []
        self.weight = {}
        self.birth = {}
        self.arrival = {}
        self.frames = []
        self.free = 0
        self.source = F(0)
        self.minted = F(0)
        self.writes = F(0)
        self.reads = 0
        self.free_reads = 0
        self.build_meter = F(0)
        self.read_meter = F(0)
        self.invalid_pairs = []
        self.immediate = 0
        self.absorbed = 0

    def wt(self, mask):
        return sum((self.weight[x] for x in bits(mask)), F(0))

    def active(self):
        return [a for p in self.pools.values() for f in p.files for a in f.atoms]

    def _issue(self, mask, previous, first=None, count=1):
        self.clock += 1
        w = self.wt(mask)
        atom = Run(mask, w, dyadic(w), self.time if first is None else first,
                   count, min(self.birth[x] for x in bits(mask)), self.clock)
        assert atom.until - 2 * atom.scale == self.time
        for old in previous:
            # At a new event only the final atom of a previous run can be alive.
            if old.until <= atom.first:
                continue
            assert not old.mask & atom.mask
            before = old.until - old.scale
            if atom.service(old.until) > atom.service(before):
                if atom.left <= old.right:
                    self.invalid_pairs.append((old, atom))
                    assert self.eager_equal, (old, atom)
        self.runs.append(atom)
        self.minted += w * count
        # Charge the owner even if the unchanged file could be retained.
        self.build_meter += w * count
        return atom

    def _activate(self, mask, triggered):
        previous = self.active()
        leftovers = []
        for scale in triggered:
            pool = self.pools.pop(scale)
            for file in pool.files:
                if file.until <= self.time:
                    assert not mask & file.mask
                    mask |= file.mask
                else:
                    leftovers.append(file)
        level = dyadic(self.wt(mask))
        assert all(k <= level for k in triggered)
        if self.eager_equal:
            # This deliberately invalid version extracts ALL mature material
            # even from a same-scale pool which is not due.
            while True:
                for k in sorted(self.pools):
                    if k <= level:
                        for file in self.pools[k].files:
                            if file.until <= self.time:
                                mask |= file.mask
                if dyadic(self.wt(mask)) == level:
                    break
                level = dyadic(self.wt(mask))
        for k in sorted(list(self.pools)):
            if k <= level:
                self.absorbed += 1
                leftovers.extend(f for f in self.pools.pop(k).files if not f.mask & mask)
        owner = self._issue(mask, previous)
        files = leftovers + [Piece.make((owner,))]
        assert all(f.w < 2 * level and f.until <= owner.until for f in files)
        files.sort(key=lambda f: (f.until, f.mask))
        total = F(0)
        n = 0
        while n < len(files) and total + files[n].w < 2 * level:
            total += files[n].w
            n += 1
        assert n > 0
        if n > 1:
            self.build_meter += total
            merged = Piece.make(a for f in files[:n] for a in f.atoms)
            files = [merged] + files[n:]
        self.pools[level] = Pool(owner, files)

    def _settle(self):
        repetitions = 0
        while True:
            due = []
            for k, p in self.pools.items():
                mature = sum(f.w for f in p.files if f.until <= self.time)
                if p.owner.until <= self.time or mature >= 2 * k:
                    due.append(k)
            if not due:
                break
            self._activate(0, due)
            self.immediate += int(repetitions > 0)
            repetitions += 1
        self._check_state()

    def _check_state(self):
        assert disjoint_union([self.free] + [a.mask for a in self.active()]) == sum(self.weight)
        for k, p in self.pools.items():
            assert p.owner.scale == k and self.time < p.owner.until
            assert p.owner in (a for f in p.files for a in f.atoms)
            assert all(f.until <= p.owner.until and f.w < 2 * k for f in p.files)
            assert sum(f.until <= self.time for f in p.files) <= 1
            living = sum(a.until > self.time for f in p.files for a in f.atoms)
            assert 1 <= living and len(p.files) <= living + 1 <= 2 * living

    def _move(self, t):
        assert t > self.time
        self.read_meter += (t - self.time) * sum(len(p.files) for p in self.pools.values())
        self.time = t

    def _advance(self, end):
        while self.time < end:
            if self.compress and self.pools:
                k = min(self.pools)
                p = self.pools[k]
                if len(p.files) == 1 and len(p.files[0].atoms) == 1:
                    barrier = min([end] + [f.until for j, q in self.pools.items() if j != k
                                           for f in q.files if f.until > self.time])
                    first = p.owner.until
                    if first < barrier:
                        n = ceil((barrier - first) / (2 * k))
                        self._move(first + (n - 1) * 2 * k)
                        a = self._issue(p.owner.mask, self.active(), first, n)
                        self.pools[k] = Pool(a, [Piece.make((a,))])
                        self._check_state()
                        continue
            t = min([end] + [f.until for p in self.pools.values() for f in p.files
                             if f.until > self.time])
            self._move(t)
            self._settle()

    def step(self, batch):
        """Accept one new batch and produce the physical partition at its query."""
        if batch is None:
            batch = ()
        elif not isinstance(batch, (tuple, list)):
            batch = (batch,)
        self.clock += 1
        mask = 0
        for raw in batch:
            if isinstance(raw, float) or F(raw) < 0:
                raise ValueError("exact nonnegative weights are required")
            bit = 1 << len(self.weight)
            mask |= bit
            self.weight[bit] = F(raw)
            self.birth[bit] = self.clock
            self.arrival[bit] = len(self.frames)
        w = self.wt(mask)
        self.source += w
        if w:
            self._activate(mask, [])
            self._settle()
        else:
            self.free |= mask
        self._advance(self.time + 1)
        files = {f.mask for p in self.pools.values() for f in p.files}
        if self.free:
            self.free_reads += 1
            files.add(self.free)
        assert disjoint_union(files) == sum(self.weight)
        prev = self.frames[-1] if self.frames else set()
        # Every physical predecessor remains whole. There are no splits.
        assert all(any(old & file == old for file in files) for old in prev if old & ~self.free)
        self.writes += sum(self.wt(m) for m in files - prev)
        self.reads += len(files)
        self.frames.append(files)
        assert self.writes <= self.build_meter <= 3 * self.minted
        assert self.reads - self.free_reads <= self.read_meter <= 4 * self.minted
        return tuple(sorted(files))

    @property
    def cost(self):
        return self.writes + self.reads

    def certificate(self):
        """Recompute y independently from archived service windows and check all cuts."""
        n = len(self.frames)
        y = {x: [F(0)] * (n + 1) for x in self.weight}
        for a in self.runs:
            for j in range(int(a.first) + 1, min(n, ceil(a.until)) + 1):
                density = (a.service(j) - a.service(j - 1)) / a.scale
                if density:
                    for x in bits(a.mask):
                        y[x][j] += density * self.weight[x]
        for row in y.values():
            for j in range(1, n + 1):
                row[j] += row[j - 1]
        for lo in range(n):
            old = [x for x in y if self.arrival[x] <= lo]
            for hi in range(lo + 1, n + 1):
                excess = sum(max(0, y[x][hi] - y[x][lo] - self.weight[x]) for x in old)
                assert excess <= 2 * (hi - lo), (lo, hi, excess)
        Y = sum(row[n] for row in y.values())
        assert self.minted <= self.source + Y
        return Y


def simulate(batches: Iterable, **options):
    s = Scheduler(**options)
    for batch in batches:
        s.step(batch)
    return s
