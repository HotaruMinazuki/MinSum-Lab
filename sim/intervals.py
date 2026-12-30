"""Unrestricted exact optimizer for time-dependent additive costs and paper LSM.

No laminarity, newest-first, partition or no-idle assumption. Search over
interval *end times*, using independent weighted cover DPs per record.
"""
from __future__ import annotations

from math import inf
from typing import Iterable

from .exact import SearchLimit, newest_optimum
from .model import Batch, Trace, frames, members, score, validate_k


def _events(xs):
    events, q, cost = [], [], []
    blank = 0
    for f in frames(xs):
        if not f.universe:
            blank += 1
            continue
        if not f.batch and events and f.sizes == events[-1].sizes:
            q[-1] += 1
            continue
        row = tuple(z if f.latest >> i & 1 else 0 for i, z in enumerate(f.sizes))
        if not f.batch and cost and row == cost[-1]:
            q[-1] += 1
            continue
        events.append(f)
        q.append(1)
        cost.append(row)
    return events, q, cost, blank


def _recover(xs, fs, q, cost, leading, ends, k):
    """Independent forward weighted interval-cover DP to recover a witness."""
    n = len(fs)
    assignment = [0] * n
    for a, frame in enumerate(fs):
        for bit in members(frame.batch):
            x = bit.bit_length() - 1
            d = [inf] * (n + 1)
            path = [()] * (n + 1)
            d[a] = 0
            for i in range(a, n):
                end = ends[i]
                if end < i or d[i] == inf:
                    continue
                price = d[i] + cost[i][x]
                route = path[i] + (i,)
                for j in range(i + 1, end + 2):
                    if price < d[j]:
                        d[j], path[j] = price, route
            if d[n] == inf:
                raise AssertionError("uncovered record")
            for i in path[n]:
                assignment[i] |= bit
    covers = [()] * leading
    for t in range(n):
        alive = dict.fromkeys(assignment[i] for i in range(t + 1)
                              if ends[i] >= t and assignment[i])
        covers.extend([tuple(alive)] * q[t])
    return score(xs, covers, k, lift=True)


def interval_optimum(xs: Iterable[Batch], k=None, *, limit=2_000_000,
                     stats: dict | None = None) -> Trace:
    """Search over interval endpoints in decreasing order of start times.

    limit bounds the number of recursion nodes (None disables the bound).
    A stopped search raises SearchLimit; no incumbent is reported as OPT.
    """
    validate_k(k)
    xs = tuple(xs)
    fs, q, w, leading = _events(xs)
    n = len(fs)
    if stats is not None:
        stats.update(events=n, nodes=0, improved=False)
    if n > 128:
        raise SearchLimit("interval enumeration is for small event counts (≤128)")
    incumbent = newest_optimum(xs, k, fast=False)
    if not n:
        return incumbent
    best = incumbent.cost
    lower = sum(f.global_weight(f.batch) for f in fs) + (0 if k else sum(q))
    if lower == best:
        return incumbent
    # Each row stores the minimum cost of covering [j,n) with intervals that
    # have already been selected. A row is needed only before its item's birth
    # has been processed. All quantities are exact, with inf marking impossible.
    occupancy = [0] * n
    ends = [-1] * n
    chosen = None
    nodes = 0
    initial = [(inf,) * n + (0,)] * len(w[-1])

    def visit(i, table, spent):
        nonlocal chosen, best, nodes
        nodes += 1
        if limit is not None and nodes > limit:
            raise SearchLimit(f"interval search exceeded {limit} nodes")
        if spent >= best:
            return
        if i < 0:
            if not all(occupancy):
                raise AssertionError("incomplete interval schedule")
            chosen = tuple(ends)
            best = spent
            return
        old = len(w[i - 1]) if i else 0
        total = len(w[i])
        if old == total:
            ends[i] = -1
            visit(i - 1, table, spent)
        extra = 0
        for e in range(i, n):
            if k is not None and occupancy[e] == k:
                break
            if k is None and occupancy[e]:
                extra += q[e]
            if spent + extra >= best:
                break
            if any(table[x][e + 1] == inf for x in range(old, total)):
                continue
            future = sum(table[x][e + 1] for x in range(old, total))
            subtotal = spent + extra + future
            if subtotal >= best:
                continue
            new = []
            for x in range(old):
                row = table[x]
                if row[e + 1] != inf:
                    option = w[i][x] + row[e + 1]
                    row = row[:i] + tuple(min(y, option) for y in row[i:e + 1]) + row[e + 1:]
                new.append(row)
            ends[i] = e
            for j in range(i, e + 1):
                occupancy[j] += 1
            visit(i - 1, new, subtotal)
            for j in range(i, e + 1):
                occupancy[j] -= 1

    visit(n - 1, initial, lower)
    if stats is not None:
        stats.update(nodes=nodes, improved=chosen is not None)
    if chosen is None:
        return incumbent
    result = _recover(xs, fs, q, w, leading, chosen, k)
    if result.cost != best:
        raise AssertionError((best, result, chosen))
    return result
