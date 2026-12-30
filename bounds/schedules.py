"""Strict newest-first schedules and an offline conversion. Pure Python 3.10+.

Nonempty insertion ranks are 1-based. A point of a history is a frozenset
of nonempty component masks. Its component masks use bit 0 for item 1.
No external compaction code, or an assumption about OPT's structure, is used.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import comb
from random import Random
from typing import Iterator


@lru_cache(maxsize=256)
def phase_depth(h: int) -> int:
    """Least d so that the inner tree can serve the first 2**h-1 writes."""
    assert h >= 0
    d = (h + 1) // 2
    while comb(2*d, d) < (1 << h):
        d += 1
    return d


def local_reads(t: int, r: int, d: int) -> int:
    """Size after t insertions in an (r,d) binomial tree (in-order)."""
    if r < 0 or d < 0 or not 0 <= t < comb(r+d, r):
        raise ValueError("outside capacity")
    count = 0
    while t:
        split = comb(r+d-1, r)
        if t < split:
            d -= 1
        else:
            count += 1
            r -= 1
            t -= split
    return count


def deterministic_reads(t: int) -> int:
    """Cover size after exactly t nonempty insertions. No dependence on horizon."""
    if t == 0:
        return 0
    h = t.bit_length() - 1
    i = t + 1 - (1 << h)
    if i == (1 << h):
        return (h+1).bit_count()
    d = phase_depth(h)
    return h.bit_count() + local_reads(i, d, d)


def deterministic_pop(t: int) -> int:
    """Merge the current insertion with this many existing newest components."""
    if t < 1:
        raise ValueError("t must be a positive nonempty insertion rank")
    return deterministic_reads(t-1) + 1 - deterministic_reads(t)


def deterministic_bound(m: int) -> int:
    """Worst-case read count and write multiplicity for any prefix of size m."""
    if m == 0:
        return 0
    h = m.bit_length() - 1
    return phase_depth(h) + (h+1).bit_length()


def shifted_width(t: int, shift: int) -> int:
    """Number of nonempty batches in the unique newly built component."""
    v = t + shift
    return t if v == 0 else min(t, v & -v)


class OnlineShift:
    """A pseudorandom test driver. The theorem uses i.i.d. fair infinite bits."""
    def __init__(self, seed: int):
        self.random = Random(seed)
        self.bits = self.shift = self.t = 0

    def append(self) -> int:
        self.t += 1
        need = (self.t-1).bit_length()
        if need > self.bits:
            self.shift |= self.random.getrandbits(need-self.bits) << self.bits
            self.bits = need
        return shifted_width(self.t, self.shift)


def run_schedule(m: int, shift: int | None = None) -> tuple[list[int], list[int]]:
    """Return per-query component counts, per-insertion build multiplicities.

    The caller supplies the length to stop the replay. The decision at t can
    only see t and the optional fixed shift. No operation is run on an empty
    batch, so a query-only stretch repeats the last count without more writes.
    """
    stack: list[int] = []
    reads: list[int] = []
    diff = [0]*(m+2)
    for t in range(1, m+1):
        if shift is None:
            k = deterministic_pop(t)
            assert 0 <= k <= len(stack)
            left = stack[-k] if k else t
            if k:
                del stack[-k:]
        else:
            left = t+1-shifted_width(t, shift)
            while stack and stack[-1] > left:
                stack.pop()
            if left < t:
                origin = stack.pop()
                assert origin == left, (m, t, left, stack)
        stack.append(left)
        diff[left] += 1
        diff[t+1] -= 1
        reads.append(len(stack))
    writes = []
    total = 0
    for i in range(1, m+1):
        total += diff[i]
        writes.append(total)
    return reads, writes


Cover = frozenset[int]


def bits(s: int) -> Iterator[int]:
    """Enumerate isolated powers of two in a nonnegative bit mask."""
    assert s >= 0
    while s:
        b = s & -s
        yield b
        s -= b


def union(cover: Cover) -> int:
    u = 0
    for s in cover:
        u |= s
    return u


def occurrences(history: list[Cover]) -> Iterator[tuple[int, int, int]]:
    """(first index, last index, component mask), indices start at 0."""
    starts: dict[int, int] = {}
    for i, c in enumerate([*history, frozenset()]):
        for s in set(starts).difference(c):
            yield starts.pop(s), i-1, s
        for s in c:
            starts.setdefault(s, i)


def validate(batches: list[int], history: list[Cover]) -> None:
    if len(batches) != len(history):
        raise ValueError("length mismatch")
    u = 0
    for b, c in zip(batches, history):
        if b < 0 or b & u:
            raise ValueError("batches must be disjoint")
        u |= b
        if union(c) != u or any(s <= 0 for s in c):
            raise ValueError("invalid cover")


def laminar_ends(e: list[int]) -> list[int]:
    """Right-to-left offline conversion in O(m^2), O(m) words of metadata."""
    m = len(e)
    f = [m-1]*m
    for i in range(m-1, -1, -1):
        if not i <= e[i] < m:
            raise ValueError("invalid end")
        if e[i] < m-1:
            # Python's max takes the first maximizing index.
            k = max(range(i+1, e[i]+2), key=f.__getitem__)
            f[i] = k-1
    return f


@dataclass
class Conversion:
    nonempty_times: list[int]
    sample_times: list[int]
    farthest: list[int]
    ends: list[int]
    history: list[Cover]


def convert(batches: list[int], source: list[Cover]) -> Conversion:
    """Offline only. Convert an arbitrary overlapping history to strict NF."""
    validate(batches, source)
    starts = [t for t, b in enumerate(batches) if b]
    reps = [min(range(i, j), key=lambda t: len(source[t]))
            for i, j in zip(starts, starts[1:]+[len(source)])]
    sample = [source[t] for t in reps]
    e = [-1]*len(sample)
    for a, b, _ in occurrences(sample):
        e[a] = max(e[a], b)
    f = laminar_ends(e)
    stack: list[tuple[int,int]] = []
    out: list[Cover] = []
    i = -1
    for batch in batches:
        if batch:
            i += 1
            while stack and stack[-1][0] < i:
                end, component = stack.pop()
                assert end == i-1
                batch |= component
            assert not stack or stack[-1][0] >= f[i]
            stack.append((f[i], batch))
        out.append(frozenset(s for _, s in stack))
    validate(batches, out)
    return Conversion(starts, reps, e, f, out)


def incidence_certificate(source: list[Cover], out: list[Cover]) -> None:
    """Check the coefficientwise two-charge certificate (all decreasing prices).

    For every old occurrence, every one of its records participates in at most
    two new writes during the lifetime of that old occurrence.
    """
    assert len(source) == len(out)
    assert all(len(x) <= len(y) for x, y in zip(out, source))
    fresh = [union(c-old) for c, old in zip(out, [frozenset()]+out)]
    assert all(len(c-old) <= 1 for c, old in zip(out, [frozenset()]+out))
    for a, b, s in occurrences(source):
        once = twice = 0
        for w in fresh[a:b+1]:
            covered = s & w
            assert not twice & covered, (a, b, s, source, out)
            twice |= once & covered
            once |= covered


def check_kraft(batches: list[int], source: list[Cover]) -> tuple[list[int],list[int]]:
    """Integer check of the read/write coding inequality on a realized path.

    A_i uses the whole cover immediately before insertion i. B_i consists of
    all occurrence IDs ever containing a designated item of that insertion.
    The proof also permits any valid subcover in place of the whole cover.
    """
    validate(batches, source)
    occ = list(occurrences(source))
    A, B = [], []
    for t, b in enumerate(batches):
        if not b:
            continue
        rep = b & -b
        a = {j for j,(l,r,_) in enumerate(occ) if l <= t-1 <= r}
        c = {j for j,(_,_,s) in enumerate(occ) if s & rep}
        assert a.isdisjoint(c)
        assert all(a & old for old in B)
        A.append(a)
        B.append(c)
    lens = [len(a)+len(b) for a,b in zip(A,B)]
    top = max(lens, default=0)
    assert sum(1 << (top-n) for n in lens) <= (1 << top)
    return list(map(len, A)), list(map(len, B))


def weighted_cost(source: list[Cover], price) -> tuple[int,int]:
    """price(t, mask) is evaluated on the complete new set, allowing LSM GC."""
    return sum(price(a,s) for a,_,s in occurrences(source)), sum(map(len,source))
