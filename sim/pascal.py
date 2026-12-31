"""Binomial schedules, dynamic full-range packing and hard-cap policies."""
from __future__ import annotations

from math import comb

from .algorithms import GreedyDual
from .deadline import Deadline
from .model import union


def volume(d, r):
    """Maximum arrivals with d live files and r occurrences per arrival."""
    if d < 0 or r < 0:
        raise ValueError("negative argument")
    return comb(d+r, d)-1


def layers(d, n):
    if type(d) is not int or d <= 0 or type(n) is not int or n < 0:
        raise ValueError("require positive capacity and nonnegative length")
    if not n:
        return 0
    lo, hi = 0, n
    while hi > lo+1:
        mid = (hi+lo)//2
        if volume(d, mid) >= n:
            hi = mid
        else:
            lo = mid
    return hi


def unit_opt(d, n):
    r = layers(d, n)
    return (n+1)*r - comb(d+r, d+1)


def retain(d, i):
    """Number of oldest runs kept intact at insertion i. No horizon."""
    if type(i) is not int or i <= 0:
        raise ValueError("positive insertion index required")
    saved = 0
    while True:
        r = layers(d, i)
        if r == 1:
            return saved+i-1
        i -= volume(d, r-1)+1
        if not i:
            return saved
        d -= 1
        saved += 1


class Pascal:
    """Build-only policy. Optionally dedicate one file to all zero batches."""
    def __init__(self, d, archive=False):
        self.d = d - int(archive)
        layers(self.d, 0)
        self.count = self.zero = 0
        self.archive = archive
        self.stack = []

    def step(self, t, batch, cover, weight):
        if batch:
            if self.archive and not weight(batch):
                self.zero |= batch
            else:
                self.count += 1
                keep = retain(self.d, self.count)
                assert 0 <= keep <= len(self.stack)
                self.stack[keep:] = [batch | union(self.stack[keep:])]
        return (*self.stack, self.zero) if self.zero else tuple(self.stack)


def _pattern(k):
    """Each yield is (number of older files to keep, free zero-run)."""
    yield 0, True
    r = 0
    while True:
        r += 1
        yield 0, False
        todo = [(1, r)]
        while todo:
            keep, left = todo.pop()
            if left < 0:
                yield keep, False
            elif keep == k:
                continue
            elif left == 0:
                yield keep, True
            else:
                # U(d,r) = U(d,r-1), X, U(d-1,r).
                todo.extend(((keep+1, left), (keep, -1), (keep, left-1)))


class Minimax:
    """Minimize the largest write count of any positive record, every prefix."""
    def __init__(self, k):
        layers(k, 0)
        self.pattern = _pattern(k)
        self.keep, self.star = next(self.pattern)
        self.stack = []
        self.phase = 0
        self.slots = 0
        self.k = k

    def step(self, t, batch, cover, weight):
        if batch:
            if self.star and weight(batch) > 0:
                self.keep, self.star = next(self.pattern)
            cut = self.keep
            assert cut <= len(self.stack)
            self.stack[cut:] = [batch | union(self.stack[cut:])]
            if not self.star:
                self.phase += cut == 0
                self.slots += 1
                assert self.phase == layers(self.k, self.slots)
                self.keep, self.star = next(self.pattern)
            else:
                assert weight(self.stack[-1]) == 0
            assert len(self.stack) <= self.k
        return tuple(self.stack)


class Portfolio:
    """Fixed-weight hard cap. Follow a reference until its cost exceeds twice the minimum."""
    def __init__(self, k, policies=None):
        self.k = k
        if policies is None:
            policies = [GreedyDual(k), Minimax(k)]
            if k > 1:
                policies.append(Pascal(k, archive=True))
        self.refs = list(policies)
        if not self.refs:
            raise ValueError("empty portfolio")
        self.old = [()] * len(self.refs)
        self.costs = [0] * len(self.refs)
        self.build = self.index = self.switches = 0

    def step(self, t, batch, cover, weight):
        for i, policy in enumerate(self.refs):
            v = tuple(policy.step(t, batch, self.old[i], weight))
            assert len(v) <= self.k
            assert union(v).bit_count() == sum(item.bit_count() for item in v)
            self.costs[i] += sum(weight(f) for f in set(v) - set(self.old[i]))
            self.old[i] = v
        if self.costs[self.index] > 2*min(self.costs):
            self.switches += 1
            self.index = min(range(len(self.refs)), key=self.costs.__getitem__)
        v = self.old[self.index]
        self.build += sum(weight(f) for f in set(v) - set(cover))
        assert self.build <= 4*len(self.refs)*min(self.costs)
        return v


class RangePacking:
    """Pack continuously live reference files for one full scan per frame."""
    lift = True

    def __init__(self, d):
        layers(d, 0)
        self.d, self.ref = d, Deadline()
        self.live = ()
        self.stack, self.owner = [], {}
        self.count = self.build = self.virtual = self.m = 0
        self.read = self.ref_read = self.max_depth = 0

    def step(self, t, batch, cover, weight):
        self.m += int(bool(batch))
        now = tuple(self.ref.step(t, batch, self.live, weight))
        for f in set(self.live) - set(now):
            self.owner.pop(f).remove(f)
        for f in sorted(set(now) - set(self.live)):
            self.count += 1
            self.virtual += weight(f)
            cut = retain(self.d, self.count)
            assert cut <= len(self.stack)
            active = {f}
            for _, other in self.stack[cut:]:
                active.update(other)
            self.stack[cut:] = [(union(active), active)]
            for g in active:
                self.owner[g] = active
        self.live = now
        result = tuple(sorted({raw for raw, active in self.stack if active}))
        self.build += sum(weight(f) for f in set(result) - set(cover))
        self.read += len(result)
        self.ref_read += len(now)
        self.max_depth = max(self.max_depth, len(result))
        assert self.count <= 2*self.m
        assert self.build <= layers(self.d, self.count)*self.virtual
        assert len(result) <= min(self.d, len(now))
        assert set(self.owner) == set(now)
        return result
