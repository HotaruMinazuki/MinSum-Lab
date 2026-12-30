"""Online 5-competitive whole-component scheduler from research/FIVE_WHOLE.md.

Standard library, exact nonnegative ints/Fractions. No next-frame information.
Files in this adapter are masks of version indices, starting from bit zero.
The controller itself keeps only current file and pool descriptions. It uses
a deadline stack with prefix minima and a meldable leftist heap per pool.

    from sim import Deadline, run
    print(run([8, 2, 1, None, 5], Deadline()))
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import ceil
from typing import Callable, NamedTuple

from .model import Number, amount


class File(NamedTuple):
    mask: int
    nominal: Number
    end: Number

    def priority(self):
        return self.end, self.mask & -self.mask


@dataclass(slots=True)
class _Heap:
    f: File
    rank: int = 1
    left: _Heap | None = None
    right: _Heap | None = None


def _meld(a: _Heap | None, b: _Heap | None) -> _Heap | None:
    """Destructive. The caller relinquishes both heaps."""
    if a is None:
        return b
    if b is None:
        return a
    if b.f.priority() < a.f.priority():
        a, b = b, a
    a.right = _meld(a.right, b)
    if a.left is None or (a.right is not None and a.left.rank < a.right.rank):
        a.left, a.right = a.right, a.left
    a.rank = 1 if a.right is None else 1 + a.right.rank
    return a


def _pop(q: _Heap) -> tuple[File, _Heap | None]:
    return q.f, _meld(q.left, q.right)


@dataclass(slots=True)
class _Pool:
    base: int
    base_mass: Number
    prefix: int
    extra_mass: Number
    end: Number
    outer: _Heap | None

    # Prefix summary over all pools through this stack entry. earliest is the
    # oldest index attaining the minimum trigger. second includes equal ties.
    due: Number = 0
    earliest: int = 0
    second: Number | None = None

    def trigger(self):
        return self.end if self.outer is None else self.outer.f.end

    def main(self):
        return File(self.base | self.prefix, self.base_mass + self.extra_mass, self.end)


@dataclass(slots=True)
class Stats:
    rounds: int = 0
    skipped: int = 0
    emitted: int = 0
    inherited: int = 0
    inherited_zero: int = 0
    transfers: int = 0
    prefix_files: int = 0
    actual_merges: int = 0
    idle_renewals: int = 0
    peak_pools: int = 0
    peak_files: int = 0
    max_fanin: int = 0
    live_mass: Number = 0


class Deadline:
    """Streaming whole-file policy. Plug into sim.run for all three models.

    advance() mutates the physical map, without copying it or enumerating
    unrelated files. step() adapts it to the cover-scoring protocol.
    If supplied, on_union(now, removed_masks, result_mask) receives actual
    virtual changes, not no-op renewals. batch bits are never in removed_masks.
    """
    lift = True

    def __init__(self, *, skip=True, on_union=None):
        self.skip = skip
        self.on_union = on_union
        self.pools: list[_Pool] = []
        self.files: dict[int, None] = {}
        self.zero = 0
        self.time = 0
        self.stats = Stats()

    def _push(self, pool: _Pool):
        stack = self.pools
        n = len(stack)
        wake = pool.trigger()
        if not stack or wake < stack[-1].due:
            pool.due, pool.earliest = wake, n
            pool.second = stack[-1].due if stack else None
        else:
            prior = stack[-1]
            pool.due, pool.earliest = prior.due, prior.earliest
            pool.second = wake if prior.second is None else min(wake, prior.second)
        assert not stack or pool.end < stack[-1].end
        stack.append(pool)
        self.stats.peak_pools = max(self.stats.peak_pools, n+1)

    def _skip_cycles(self, limit: int, weight) -> bool:
        """Collapse identical single-file rotations. Keep the boundary event."""
        if self.zero:
            return False
        p = self.pools[-1]
        # A first-to-wake singleton must be the top of the deadline stack.
        if p.earliest != len(self.pools)-1 or p.outer is not None:
            return False
        until = limit if p.second is None else min(limit, p.second)
        t = p.end
        whole = p.base | p.prefix
        w = amount(weight(whole))
        if not w or t+w >= until:
            return False
        count = ceil(Fraction(until-t, w)) - 1
        assert count > 0 and t + count*w < until <= t + (count+1)*w
        self.pools.pop()
        self._push(_Pool(whole, w, 0, 0, t+count*w, None))
        self.stats.skipped += count
        self.stats.live_mass += w - (p.base_mass + p.extra_mass)
        return True

    def _event(self, s: Number, fresh: int, weight):
        stack, files, stats = self.pools, self.files, self.stats
        stats.rounds += 1
        remove = []
        release = fresh
        retired = 0
        inherited = 0
        inherited_mass = 0
        start = s
        candidates = None
        # The oldest triggering pool and everything above it will be replaced
        # or adopted. Every popped dormant pool has a strictly earlier end.
        floor = stack[-1].earliest if stack and stack[-1].due == s else len(stack)
        while len(stack) > floor:
            p = stack.pop()
            if p.trigger() > s:
                candidates = _meld(candidates, _meld(_Heap(p.main()), p.outer))
                stats.transfers += 1
                continue
            assert p.trigger() == s
            start = max(start, p.end)
            q = p.outer
            remove.append(p.base | p.prefix)
            release |= p.prefix
            price = p.extra_mass
            while q and q.f.end <= s:
                f, q = _pop(q)
                remove.append(f.mask)
                release |= f.mask
                price += f.nominal
            if p.end == s:
                assert q is None
                release |= p.base
                price += p.base_mass
            else:
                assert price >= p.base_mass
                inherited |= p.base
                inherited_mass += p.base_mass
                candidates = _meld(candidates, q)
                stats.inherited += 1
            retired += price
        assert release and inherited_mass <= retired
        w = amount(weight(release))
        g, end = w + inherited_mass, start + w
        stats.live_mass += w - retired
        if self.zero:
            remove.append(self.zero)
        base = inherited | release | self.zero
        if not g:
            assert not candidates
            self.zero = base
            out = base
        else:
            assert s < end <= s + g
            self.zero = 0
            stats.emitted += int(w > 0)
            stats.inherited_zero += int(w == 0)
            while stack and stack[-1].end <= end:
                p = stack.pop()
                assert p.trigger() > s
                candidates = _meld(candidates, _meld(_Heap(p.main()), p.outer))
                stats.transfers += 1
            prefix, total = 0, 0
            while candidates and total + candidates.f.nominal < g:
                f, candidates = _pop(candidates)
                assert s < f.end <= end
                prefix |= f.mask
                total += f.nominal
                remove.append(f.mask)
                stats.prefix_files += 1
            self._push(_Pool(base, g, prefix, total, end, candidates))
            out = base | prefix
        if len(remove) == 1 and out == remove[0]:
            stats.idle_renewals += 1
            return
        for mask in remove:
            del files[mask]
        files[out] = None
        n_inputs = len(remove) + bool(fresh)
        stats.max_fanin = max(stats.max_fanin, n_inputs)
        stats.actual_merges += int(n_inputs > 1)
        stats.peak_files = max(stats.peak_files, len(files))
        if self.on_union is not None:
            self.on_union(s, tuple(remove), out)

    def advance(self, t: int, batch: int, weight: Callable[[int], Number]):
        if t != self.time+1:
            raise ValueError("advance consumes one consecutive query step")
        if batch:
            self._event(t-1, batch, weight)
        while self.pools and self.pools[-1].due < t:
            if self.skip:
                self._skip_cycles(t, weight)
            self._event(self.pools[-1].due, 0, weight)
        self.time = t

    def step(self, t, batch, cover, weight):
        self.advance(t, batch, weight)
        return self.files.keys()


def static_stream(weights):
    """Scalar version with no historical masks. None means an empty batch."""
    from .scalar import stream
    return stream(weights)
