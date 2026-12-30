"""Exact offline solvers. See PROOFS.md for hypotheses and derivations."""
from __future__ import annotations

from functools import lru_cache
from math import inf
from typing import Iterable

from .model import (
    Batch, Cover, Decay, KV, Number, Trace, frames, score, union, unpack, validate_k,
)


class SearchLimit(RuntimeError):
    """A deliberately bounded exponential search exhausted its allowed nodes."""


def _profile(xs):
    """Separate the query count after an insertion from the batch weight."""
    wt, q, positions, ids = [], [], [], [0]
    extended = False
    for t, raw in enumerate(xs):
        items = unpack(raw)
        if not items:
            if q:
                q[-1] += 1
            continue
        extended |= any(isinstance(x, (KV, Decay)) for x in items)
        wt.append(0 if extended else sum(items))
        q.append(1)
        positions.append(t)
        ids.append(((ids[-1] + 1) << len(items)) - 1)
    return wt, q, positions, ids, extended


def _tree(w, q, k=None, *, fast=True, rebuild=None):
    """Return optimum and optimal action start for every nonempty insertion.

    Half-open intervals [i,j). A root h does a full merge of [i,h].
    In a k-limited tree only the right subtree consumes one unit of k.
    """
    validate_k(k)
    n = len(w)
    if len(q) != n:
        raise ValueError("one query multiplicity required per batch")
    if not n:
        return 0, []
    if rebuild is not None:
        fast = False
    W, Q = [0], [0]
    for x, y in zip(w, q, strict=True):
        W.append(W[-1] + x)
        Q.append(Q[-1] + y)
    if k is not None and k >= n:
        return (W[-1] if rebuild is None else sum(rebuild[h][h] for h in range(n))), list(range(n))
    roots = []
    prev = None
    layers = k or 1
    for layer in range(1, layers + 1):
        dp = [[0] * (n + 1) for _ in range(n + 1)]
        root = [[0] * (n + 1) for _ in range(n)]
        roots.append(root)
        for span in range(1, n + 1):
            for i in range(n + 1 - span):
                j = i + span
                lo, hi = i, j - 1
                if k is not None and layer == 1:
                    lo = hi
                elif k is None and fast and span > 1:
                    # Largest minimizers. The proof applies only to static w.
                    lo, hi = root[i][j - 1], root[i + 1][j]
                best = inf
                for h in range(lo, hi + 1):
                    build = W[h + 1] - W[i] if rebuild is None else rebuild[h][i]
                    val = dp[i][h] + build
                    if k is None:
                        val += dp[h + 1][j] + Q[j] - Q[h]
                    elif layer > 1:
                        val += prev[h + 1][j]
                    if val <= best:
                        best, root[i][j] = val, h
                dp[i][j] = best
        prev = dp
    starts = [0] * n
    stack = [(0, n, layers - 1)]
    while stack:
        i, j, r = stack.pop()
        if i >= j:
            continue
        h = roots[r][i][j]
        starts[h] = i
        stack.extend(((i, h, r), (h + 1, j, r if k is None else r - 1)))
    return prev[0][n], starts


def opt_cost(xs: Iterable[Batch], k=None, *, fast=True) -> Number:
    """Base only. O(m²) Min-Sum with fast=True, O(m³) reference otherwise."""
    w, q, _, _, extended = _profile(xs)
    if extended:
        raise ValueError("opt_cost is base only; use optimum(xs) for extended models")
    return _tree(w, q, k, fast=fast)[0]


def compact_cost(weights, reads, k=None, *, fast=True) -> Number:
    """Read-compressed static batches. reads[i] includes the batch's own query."""
    from .model import amount
    w, q = [amount(x) for x in weights], list(reads)
    if any(type(t) is not int or t < 1 for t in q):
        raise ValueError("compressed query counts must be positive integers")
    return _tree(w, q, k, fast=fast)[0]


def _newest(xs, profile, k=None, *, fast=True):
    w, q, positions, ids, extended = profile
    rebuild = None
    if extended:
        rebuild = []
        for f in frames(xs):
            if f.batch:
                rebuild.append([f.weight(f.universe ^ ids[i]) for i in range(len(rebuild) + 1)])
    cost, starts = _tree(w, q, k, fast=fast, rebuild=rebuild)
    path = []
    current: Cover = ()
    h = 0
    for t in range(len(xs)):
        if h < len(w) and positions[h] == t:
            merged = ids[h + 1] ^ ids[starts[h]]
            current = (*(s for s in current if not s & merged), merged)
            h += 1
        path.append(current)
    trace = score(xs, path, k)
    if trace.cost != cost:
        raise AssertionError((cost, trace))
    return trace


def newest_optimum(xs: Iterable[Batch], k=None, *, fast=True) -> Trace:
    """Strict Definition 1.6. Not an unrestricted solver for time-varying costs."""
    xs = tuple(xs)
    return _newest(xs, _profile(xs), k, fast=fast)


def optimum(xs: Iterable[Batch], k=None, *, fast=True, limit=2_000_000) -> Trace:
    """Unrestricted optimum. Theorem 4.1 is used ONLY for static base inputs."""
    xs = tuple(xs)
    profile = _profile(xs)
    if profile[-1]:
        from .intervals import interval_optimum
        return interval_optimum(xs, k, limit=limit)
    return _newest(xs, profile, k, fast=fast)


@lru_cache(maxsize=32)
def _all_states(u, k=None, partition=False):
    """Family bit j denotes the component whose record mask is j+1."""
    if u > 15:
        raise SearchLimit("direct cover enumeration supports at most four records")
    states = []
    for mask in range(1 << u):
        if k is not None and mask.bit_count() > k:
            continue
        seen = 0
        rest = mask
        while rest:
            b = rest & -rest
            s = b.bit_length()
            if partition and (seen & s):
                break
            seen |= s
            rest -= b
        else:
            if seen == u:
                states.append(mask)
    return tuple(states)


def _decode(mask: int) -> Cover:
    return tuple(j + 1 for j in range(mask.bit_length()) if mask >> j & 1)


def brute(xs: Iterable[Batch], k=None, *, limit=1_000_000, partition=False,
          no_idle=False) -> Trace:
    """Literal depth-first enumeration of cover sequences. No cost pruning."""
    validate_k(k)
    xs = tuple(xs)
    fs = list(frames(xs))
    if fs and fs[-1].universe > 7:
        raise SearchLimit("brute force supports up to three records")
    tables = []
    for f in fs:
        options = tuple(_decode(x) for x in _all_states(f.universe, k, partition))
        weights = [f.weight(s) for s in range(f.universe + 1)]
        tables.append((options, weights))
    best, result, seen = inf, None, 0
    path: list[Cover] = []

    def visit(t, prev, accrued):
        nonlocal best, result, seen
        seen += 1
        if limit is not None and seen > limit:
            raise SearchLimit(f"brute search exceeded {limit} nodes")
        if t == len(fs):
            if accrued < best:
                best, result = accrued, tuple(path)
            return
        opts, w = tables[t]
        if no_idle and not fs[t].batch:
            opts = (prev,)
        for curr in opts:
            added = sum(w[s] for s in curr if s not in prev)
            path.append(curr)
            visit(t + 1, curr, accrued + added + (0 if k else len(curr)))
            path.pop()

    visit(0, (), 0)
    trace = score(xs, result, k)
    if trace.cost != best:
        raise AssertionError("brute witness mismatch")
    return trace


def cover_dp(xs: Iterable[Batch], k=None, *, partition=False, no_idle=False) -> Trace:
    """Exact powerset-of-powerset DP, independent of item separability.

    Uses the elementary min-plus transform for each component. States include
    overlapping covers and even components wholly redundant at the current step.
    """
    validate_k(k)
    xs = tuple(xs)
    best, path = family_dp(frames(xs), k, partition=partition, no_idle=no_idle)
    trace = score(xs, path, k)
    if trace.cost != best:
        raise AssertionError((best, trace))
    return trace


def family_dp(stream, k=None, *, partition=False, no_idle=False):
    """Min-plus transitions on arbitrary frames offering universe,batch,weight."""
    validate_k(k)
    a = [0]
    parents = []
    old = 0
    for f in stream:
        u = f.universe
        if u > 15:
            raise SearchLimit("cover_dp supports at most four record versions")
        arg = list(range(len(a)))
        if no_idle and not f.batch:
            if k is None:
                for j in _all_states(u, k, partition):
                    a[j] += j.bit_count()
            parents.append(arg)
            continue
        # First transform choices of old components.
        for s in range(1, old + 1):
            b = 1 << (s - 1)
            w = f.weight(s)
            for base in range(0, len(a), 2 * b):
                for j in range(base, base + b):
                    p, r = a[j], a[j + b]
                    if r < p:
                        a[j], arg[j] = r, arg[j + b]
                    elif p != inf and p + w < r:
                        a[j + b], arg[j + b] = p + w, arg[j]
        # New coordinates did not exist previously: their 1 entries cost w.
        for s in range(old + 1, u + 1):
            w = f.weight(s)
            a.extend([p + w if p != inf else inf for p in a])
            arg *= 2
        b = [inf] * len(a)
        for j in _all_states(u, k, partition):
            b[j] = a[j] + (0 if k else j.bit_count())
        a, old = b, u
        parents.append(arg)
    end = min(range(len(a)), key=a.__getitem__)
    best = a[end]
    rev = []
    for arg in reversed(parents):
        rev.append(_decode(end))
        end = arg[end]
    return best, tuple(reversed(rev))
