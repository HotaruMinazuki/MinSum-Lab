"""Independent interval certificate checks for deadline pools.

This module never consults the internals of a physical pool. Its inputs are
the realized atom runs, snapshots of current weights, and the reported cover.
"""
from __future__ import annotations
from fractions import Fraction as F
from typing import Sequence

try:
    from .pools import Atom, DeadlinePools, bits, total_mask
except ImportError:
    from pools import Atom, DeadlinePools, bits, total_mask


def exposure(a: Atom, count: int, x: F):
    """Measure of the first count service intervals to the left of x."""
    if x <= a.start:
        return F(0)
    period = a.end-a.start
    full = min(count, (x-a.start)//period)
    part = (max(F(0), x-full*period-a.begin) if full < count else F(0))
    return full*(a.end-a.begin) + part


def verify_all_intervals(rows, y):
    """The worst subset of U_a contains exactly the positive excesses."""
    value = F(0)
    assert len(rows) == len(y)
    for i, weights in enumerate(rows):
        assert len(weights) == len(y[i]) and all(d >= 0 for d in y[i])
        value += sum(y[i])
        h = [-v for v in weights]
        for j in range(i, len(rows)):
            excess = F(0)
            for k in range(len(h)):
                h[k] += y[j][k]
                if h[k] > 0:
                    excess += h[k]
            if excess > j-i+1:
                raise AssertionError(("interval", i+1, j+1, excess,
                                      [k for k, v in enumerate(h) if v > 0]))
    return value


def score_rows(rows, paths):
    build, read, prev = F(0), 0, set()
    for row, cover in zip(rows, paths, strict=True):
        union = 0
        assert len(cover) == len(set(cover))
        for m in cover:
            assert m > 0
            union |= m
        assert union == (1 << len(row))-1
        for mask in set(cover)-prev:
            build += sum(row[b.bit_length()-1] for b in bits(mask))
        read += len(cover)
        prev = set(cover)
    return build, read


def reconstruct(policy: DeadlinePools, *, strict=True):
    """Return a dual on the actual steps. No event is rounded to an integer."""
    assert policy.audit
    rows, book, params = policy.rows, policy.book, policy.p
    C = params.bound
    factor = params.c/(C*params.serve)
    assert factor <= 1 and params.serve*factor <= 1
    y = []
    arrivals = 0
    for row in rows:
        charge = [F(0)]*arrivals + list(row[arrivals:])
        y.append(charge)
        arrivals = len(row)
    mass, duration, serv = F(0), F(0), F(0)
    witnesses = []
    for a, count in policy.history:
        assert count > 0 and a.mass > 0 and a.old >= 0
        assert a.begin == a.start+params.wait*a.old
        assert a.end == a.begin+params.serve*a.mass
        assert count == 1 or a.old == a.mass
        period = a.end-a.start
        last = a.end+(count-1)*period
        low_rank = a.left
        if strict:
            witnesses = [(e, r) for e, r in witnesses if e > a.start]
            for e, r in witnesses:
                if low_rank <= r:
                    assert e <= a.begin, ("overlapping old responsibility",
                                          a, e, r, low_rank, rows)
            witnesses.append((last, a.rank+count-1))
        mass += count*a.mass
        duration += count*period
        for i in range(int(a.begin), min(len(rows), -(-last//1))):
            dt = exposure(a, count, i+1) - exposure(a, count, i)
            if not dt:
                continue
            assert 0 < dt <= 1
            for bit in bits(a.mask):
                k = bit.bit_length()-1
                exposed = dt*rows[i][k]/a.mass
                serv += exposed
                y[i][k] += factor*exposed
    guards = policy.past_guards.copy()
    if policy.guard:
        guards.append((*policy.guard, policy.now))
    zero_dual = zero_paid = F(0)
    for bit, start, safe, end in guards:
        zero_paid += min(safe, end)-start
        if safe >= end:
            continue
        zero_dual += end-safe
        index = bit.bit_length()-1
        for i in range(int(safe), -(-end//1)):
            assert rows[i][index] == 0
            y[i][index] += (min(end, i+1)-max(safe, i))/C
        if strict:
            for a, count in policy.history:
                last = a.end+(count-1)*(a.end-a.start)
                if a.begin < end and last > safe:
                    assert a.rank+count-1 < policy.birth[bit], (
                        "zero representative collision", a, bit, start, safe, end)
    assert (zero_paid, zero_dual) == (book.guard_paid, book.guard_dual)
    assert mass == book.activation_mass
    assert duration == book.lifetimes
    assert book.absorbed_drop <= book.initial
    assert mass <= book.initial+serv/params.serve
    copies = 1 if getattr(policy, "partial", False) else 2
    assert book.reads <= copies*duration + zero_paid + zero_dual
    assert book.writes <= mass + book.prefixes + book.repairs
    assert book.prefixes <= duration/params.wait
    assert book.repairs + zero_paid + duration/params.wait + copies*duration + mass <= (
        params.c*mass + (1+copies*params.wait)*(book.absorbed_drop-book.initial))
    value = sum(map(sum, y))
    assert book.cost <= C*value
    if strict:
        assert value == verify_all_intervals(rows, y)
    return tuple(map(tuple, y))


def audit(policy: DeadlinePools, paths: Sequence[tuple[int, ...]], *, strict=True):
    assert score_rows(policy.rows, paths) == (policy.book.writes, policy.book.reads)
    return reconstruct(policy, strict=strict)
