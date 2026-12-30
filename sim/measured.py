"""Executable finite-precision threshold scheduler. See research/BALANCE.md.

The independent Python model discards proof-only credit and issuance times.
A job interval carries descending heights on consecutive clock slots.
The controller sees only one batch and one price row at a time.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import isqrt
from .model import members, union, amount


def precision(t, n):
    """t is 1-based. n counts all versions ever inserted before this query."""
    return 1 << (10*(n+1)*t*(t+1)).bit_length()


def quote(price, grid, fixed=False, upper=False):
    """Floor, or optionally ceil, of grid * alpha * price with exact arithmetic."""
    v = amount(price)
    n, d = grid*v.numerator, v.denominator
    if fixed:
        return (n + (d-1 if upper else 0)) // d
    return (isqrt(3*n*n) - n)//d + int(upper and n != 0)


@dataclass(slots=True)
class File:
    mask: int
    due: int
    # (record, low inclusive, high exclusive, first service slot)
    jobs: list[tuple[int, int, int, int]]

    def trim(self, weights, scale):
        self.due *= scale
        kept = []
        for x, lo, hi, start in self.jobs:
            top = min(weights[x], hi*scale)
            if top > lo*scale:
                kept.append((x, lo*scale, top, (start+hi)*scale-top))
        self.jobs = kept


@dataclass(slots=True)
class Pool:
    root: File
    rest: list[File]
    wake: int


def rank(p):
    return p.wake, -p.root.due


def rebuild(group, now, base):
    issued, pending = [], []
    end = base
    for f in group:
        for x, lo, hi, start in f.jobs:
            used = min(hi-lo, max(0, now-start))
            if used:
                issued.append((x, hi-used, hi, end))
                end += used
            if used < hi-lo:
                pending.append((x, lo, hi-used, start+used))
    return File(union(f.mask for f in group), end, issued + pending)


def arrange(time, base, available, pools):
    """Lock by earliest deadline. Move the absorption cutoff only after a lock."""
    todo = list(available)
    locked = []
    gap = cutoff = base.due
    while True:
        outside = []
        for p in pools:
            if p.root.due <= cutoff:
                todo.extend([p.root, *p.rest])
            else:
                outside.append(p)
        pools = outside
        if locked and gap <= locked[-1].due:
            wake = locked[-1].due
            break
        ordered = sorted(todo, key=lambda f: f.due)
        outer = min(pools, key=rank, default=None)
        if ordered and ordered[0].due <= gap and (outer is None or ordered[0].due <= outer.wake):
            f, todo = ordered[0], ordered[1:]
            locked.append(f)
            gap -= f.due - time
            cutoff = rebuild(locked, time, base.due).due
            continue
        if outer is not None and outer.wake < gap:
            pools.sort(key=rank)
            outer.rest.append(base)
            if locked:
                outer.rest.append(rebuild(locked, time, base.due))
            outer.rest.extend(todo)
            return pools
        wake = gap
        break
    if not locked:
        assert not todo
        return [Pool(base, [], base.due), *pools]
    return [Pool(rebuild(locked, time, base.due), [base, *todo], wake), *pools]


class Measured:
    """Use fixed=True only for static additive inputs. The default handles LSM."""
    lift = True

    def __init__(self, fixed=False, upper=False):
        self.fixed = fixed
        self.upper = upper
        self.weights = []
        self.pools = []
        self.grid = 1
        self.events = 0
        self.steps = 0

    def step(self, t, batch, cover, weight):
        n = len(self.weights) + batch.bit_count()
        grid = precision(t, n)
        return self.observe(batch, [quote(weight(1 << x), grid, self.fixed, self.upper)
                                    for x in range(n)])

    def observe(self, batch, estimates):
        n = len(estimates)
        if n < len(self.weights) or batch != (1 << n) - (1 << len(self.weights)):
            raise ValueError("expected contiguous new IDs in arrival order")
        if any(type(x) is not int or x < 0 for x in estimates):
            raise ValueError("expected natural estimates")
        grid = precision(self.steps+1, n)
        mult = grid//self.grid
        weights = [min(z+1, self.weights[x]*mult) if x<len(self.weights) else z+1
                   for x, z in enumerate(estimates)]
        for pool in self.pools:
            pool.wake *= mult
            for f in [pool.root, *pool.rest]:
                f.trim(weights, mult)
        now = self.steps*grid
        until = now+grid
        if batch:
            end, jobs = now, []
            for bit in members(batch):
                x = bit.bit_length()-1
                jobs.append((x, 0, weights[x], end))
                end += weights[x]
            self.pools = arrange(now, File(batch, end, jobs), [], self.pools)
        while self.pools:
            first = min(self.pools, key=rank)
            if first.wake >= until:
                break
            assert now <= first.wake
            now = first.wake
            rest = sorted(self.pools, key=rank)[1:]
            f = rebuild([first.root], now, first.root.due)
            self.pools = arrange(now, f, first.rest, rest)
            self.events += 1
            now += 1
        self.steps += 1
        self.grid, self.weights = grid, weights
        return tuple(f.mask for p in self.pools for f in [p.root, *p.rest])
