"""Causal interval dual and offline rounding for arbitrary decreasing weights.

Indices 1..n are real time. We split each record only at drops observed by
the current endpoint. A live zero-size remainder is kept as a marker.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

from .model import Batch, Number, Trace, frames, score
from .verify import verify_dual


@dataclass(frozen=True, slots=True)
class Piece:
    idx: int
    birth: int
    death: int          # first inactive step, n+1 for a surviving remainder
    size: Number


@dataclass(frozen=True, slots=True)
class Certificate:
    y: tuple[tuple[Number, ...], ...]
    value: Number
    first_build: Number
    drops: Number
    path: Trace
    roots: tuple[tuple[int, int, int], ...]  # (left time, right time, merge time)
    pieces: int


def _split(rows):
    """Descending priority by record, then by later death."""
    n = len(rows)
    records = [[] for _ in rows[-1]] if rows else []
    for t, row in enumerate(rows, start=1):
        old = rows[t - 2] if t > 1 else ()
        if len(row) < len(old):
            raise ValueError("record histories cannot disappear")
        for i, v in enumerate(row):
            if v < 0 or i < len(old) and old[i] < v:
                raise ValueError("negative or increasing weight")
            if i >= len(old):
                records[i].append(Piece(i, t, n + 1, v))
            elif old[i] > v:
                live = records[i][-1]
                records[i][-1] = Piece(i, live.birth, t, old[i] - v)
                records[i].append(Piece(i, live.birth, n + 1, v))
    return [p for xs in reversed(records) for p in reversed(xs)]


def _audit_slack(H, n):
    """Check all prefix minima in linear time per real endpoint."""
    prev = []
    for t in range(1, n + 1):
        best, prev_inc, cur = t + 1, 1, []
        for a in range(1, t + 1):
            best = min(best, H[t][a])
            if best < 0:
                raise AssertionError(("negative slack", a, t, H))
            cur.append(best)
            if a < t:
                inc = best - prev[a - 1]
                if not 0 <= inc <= prev_inc:
                    raise AssertionError(("prefix monotonicity", a, t, inc, prev_inc, H))
                prev_inc = inc
        prev = cur


def _solve(rows, *, audit=False, roots=False):
    n = len(rows)
    pieces = _split(rows)
    H = [None] + [[None] + [t - a + 1 for a in range(1, t + 1)] for t in range(1, n + 1)]
    y = [[0] * len(row) for row in rows]
    tight = {}
    for index, p in enumerate(pieces):
        i, l, d, w = p.idx, p.birth, p.death, p.size
        D = [0] * (n + 1)
        for t in range(l, n + 1):
            if t < d:
                D[t] = w + min(D[a - 1] + H[t][a] for a in range(l, t + 1))
            else:
                D[t] = D[t - 1]
            inc = D[t] - D[t - 1]
            if inc < 0 or t > l and inc > 1:
                raise AssertionError(("bad increment", p, t, inc))
            y[t - 1][i] += inc
            for a in range(l, min(d, t + 1)):
                H[t][a] -= max(0, D[t] - D[a - 1] - w)
        if audit:
            _audit_slack(H, n)
        if roots and (index + 1 == len(pieces) or pieces[index + 1].birth != l):
            for t in range(l, n + 1):
                tight[l, t] = next(a for a in range(l, t + 1) if H[t][a] == 0)
    return tuple(map(tuple, y)), tight, pieces


def _global_row(f):
    return tuple(w if f.latest >> i & 1 else 0 for i, w in enumerate(f.sizes))


class DecliningDual:
    """Transparent reference implementation. Recomputes using only the prefix.

    Time and space are polynomial in number of records, drops and steps, not
    in numeric weight magnitudes. The full-prefix check guards against accidental
    lookahead if the piece-ordering convention is changed.
    """
    def __init__(self, *, audit=False):
        self.rows = []
        self.y = ()
        self.value = 0
        self.audit = audit

    def step(self, current_weights):
        """One exact current weight per logical record, including obsolete zeros."""
        from .model import amount
        self.rows.append(tuple(amount(x) for x in current_weights))
        full, _, _ = _solve(self.rows, audit=self.audit)
        if full[:-1] != self.y:
            raise AssertionError(("previous dual changed after a new drop", self.y, full))
        self.y = full
        self.value += sum(full[-1])
        return full[-1]


def declining_rows(xs: Iterable[Batch], *, audit=False):
    """Fully online. Every yield consumes just one input step."""
    d = DecliningDual(audit=audit)
    for f in frames(xs):
        yield d.step(_global_row(f))


def declining_certificate(xs: Iterable[Batch], *, audit=False) -> Certificate:
    """Get causal lower bound Y and an offline witness costing ≤ Y + drops."""
    xs = tuple(xs)
    fs = list(frames(xs))
    rows = tuple(_global_row(f) for f in fs)
    y, tight, pieces = _solve(rows, audit=audit, roots=True)
    value = sum(map(sum, y))
    first = sum(f.global_weight(f.batch) for f in fs)
    drops = first - (sum(rows[-1]) if rows else 0)
    if audit:
        check = verify_dual(xs, y)
        if not check.feasible or check.value != value:
            raise AssertionError((xs, y, check))
        if tuple(declining_rows(xs)) != y:
            raise AssertionError("prefix mismatch")
    path = [[] for _ in fs]
    anchors = []
    pending = [(1, len(fs))]
    while pending:
        a, b = pending.pop()
        if a > b:
            continue
        h = next((s for s in range(a, b + 1) if fs[s - 1].batch), None)
        if h is None:
            continue
        r = tight[h, b]
        prior = 0 if a == 1 else fs[a - 2].universe
        S = fs[r - 1].universe ^ prior
        anchors.append((a, b, r))
        for t in range(r, b + 1):
            path[t - 1].append(S)
        if audit:
            supply = sum(sum(y[t - 1][prior.bit_length():fs[r - 1].universe.bit_length()])
                         for t in range(r, b + 1))
            minimum = b - r + 1 + fs[b - 1].global_weight(S)
            if supply < minimum:
                raise AssertionError(("unpaid root", xs, a, b, r, supply, minimum))
        pending.extend(((r + 1, b), (a, r - 1)))
    # Every birth is a suffix of logical batches at that time. The original
    # paper-LSM charges therefore equal the global-decreasing charges.
    witness = score(xs, path)
    if not first <= value <= witness.cost <= value + drops:
        raise AssertionError((xs, value, witness, drops, anchors))
    return Certificate(y, value, first, drops, witness, tuple(anchors), len(pieces))
