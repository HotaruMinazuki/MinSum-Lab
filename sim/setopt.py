"""Independent exact optima for set prices, with no (R1)-(R3) assumptions."""
from __future__ import annotations

from functools import lru_cache
from math import inf
from types import SimpleNamespace

from .exact import family_dp, SearchLimit
from .model import Trace, amount, validate, members


def frames_of(rows):
    size = 1
    for raw in rows:
        table = tuple(map(amount,raw))
        if len(table)<size or len(table)&(len(table)-1):
            raise ValueError("invalid version count or table length")
        yield SimpleNamespace(universe=len(table)-1, batch=len(table)-size,
                              weight=table.__getitem__)
        size = len(table)


def evaluate(rows, covers):
    prev = ()
    builds = []
    path = tuple(tuple(z) for z in covers)
    written = 0
    for f,cover in zip(frames_of(rows), path, strict=True):
        validate(cover,f.universe)
        added = set(cover).difference(prev)
        builds.append(sum(f.weight(s) for s in added))
        written += len(added)
        prev = cover
    return Trace(sum(builds),sum(map(len,path)),path,
                 max_components=max(map(len,path),default=0),
                 peak_build=max(builds,default=0), builds=written, steps=len(path))


def set_dp(rows):
    """Powerset of powerset, up to 4 record versions, arbitrary overlaps."""
    rows = tuple(rows)
    value, path = family_dp(frames_of(rows))
    result = evaluate(rows, path)
    if result.cost != value:
        raise AssertionError("transition witness failed")
    return result


def rectangle_dp(rows, *, limit=200000):
    """Min-cost set cover of all (version,time) cells by paid rectangles.

    The first uncovered point branches over every rectangle hitting it.
    No greedy choice, fractional pricing, binning, or laminarity assumption.
    """
    rows = tuple(rows)
    frames = tuple(frames_of(rows))
    lengths = [f.universe.bit_length() for f in frames]
    pos, n = [], 0
    for length in lengths:
        pos.append(n)
        n += length
    if n > 190 or max(lengths,default=0)>11:
        raise SearchLimit("rectangle enumeration exceeded the small-grid limit")
    options = [[] for _ in range(n)]
    for i,f in enumerate(frames):
        for s in range(1,f.universe+1):
            cells = 0
            for j in range(i,len(frames)):
                cells |= s << pos[j]
                r = (cells, f.weight(s)+j-i+1, s, i, j)
                for bit in members(cells):
                    options[bit.bit_length()-1].append(r)

    calls = 0
    choice = {}

    @lru_cache(None)
    def solve(need):
        nonlocal calls
        if not need:
            return 0
        calls += 1
        if limit is not None and calls > limit:
            raise SearchLimit(f"rectangle DP exceeded {limit} memo states")
        first = (need&-need).bit_length()-1
        best = inf
        # For a fixed residual demand only the cheapest first move matters.
        next_rows = {}
        for cells,price,s,i,j in options[first]:
            nxt = need & ~cells
            if nxt not in next_rows or price < next_rows[nxt][0]:
                next_rows[nxt] = (price,s,i,j)
        for nxt,(price,s,i,j) in next_rows.items():
            q = price + solve(nxt)
            if q < best:
                best = q
                choice[need] = nxt,s,i,j
        return best

    need = (1<<n)-1
    value = solve(need)
    path = [set() for _ in frames]
    while need:
        need,s,i,j = choice[need]
        for t in range(i,j+1):
            path[t].add(s)
    result = evaluate(rows, [sorted(c) for c in path])
    if result.cost != value:
        raise AssertionError("set-cover witness failed")
    return result
