"""Exact unrestricted offline Min-Sum via partitions of current heads.

States record responsibility for current heads. Their immutable files may
overlap, contain stale versions and keep rows reassigned to a newer file.
See research/OWNERS.md. The comparison side pays no merge input reads.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import ceil

from .exact import SearchLimit
from .model import Cover, Frame, Number, frames, members, union, validate
from .resident import headed


def unrounded(x):
    return x


def restrict(state: Cover, mask: int) -> Cover:
    return tuple(sorted(z for g in state if (z := g & mask)))


@dataclass(frozen=True, slots=True)
class Result:
    cost: Number
    prefixes: tuple[Number, ...]
    covers: tuple[Cover, ...]
    states: int
    projections: int


class Owners:
    """Push consecutive model.frames. Memory for costs need not grow with T.

    Frame IDs themselves are bit positions in the full version universe.
    With keep=False one may instead call advance with dense key masks,
    including the bits of all replacements in fresh. In both interfaces,
    overwritten keys are forgotten *before* the migration choice.
    """
    def __init__(self, tariff=unrounded, *, keep=False, max_heads=8):
        if tariff not in (unrounded, ceil, headed):
            raise ValueError("expected unrounded, ceil or headed")
        self.tariff = tariff
        self.max_heads = max_heads
        self.table = {(): 0}
        self.previous = 0
        self.parents = [] if keep else None
        self.states = self.projections = 0

    def push(self, f: Frame) -> Number:
        return self.advance(f.latest, f.batch & f.latest, f.global_weight)

    def advance(self, latest: int, fresh: int, weight) -> Number:
        if fresh & ~latest or latest & ~fresh & ~self.previous:
            raise ValueError("each new head requires a birth")
        if latest.bit_count() > self.max_heads:
            raise SearchLimit("current head limit exceeded")
        survivors = latest & ~fresh
        full = {}
        for state, cost in self.table.items():
            key = restrict(state, survivors)
            val = (cost, state)
            if key not in full or val < full[key]:
                full[key] = val
        result, parent = {}, {}

        def visit(stay, table, candidate):
            # Delete bits in increasing order. Each subset has one parent.
            # A table stores minima after projecting the OLD owners onto stay.
            self.projections += len(table)
            move = latest ^ stay
            charge = self.tariff(weight(move)) if move else 0
            for residual, (value, prev) in table.items():
                state = tuple(sorted(residual + (move,))) if move else residual
                bill = value + charge + len(state)
                if state not in result or bill < result[state]:
                    result[state] = bill
                    if self.parents is not None:
                        parent[state] = prev, move
            while candidate:
                bit = candidate & -candidate
                candidate ^= bit
                child = {}
                for q, val in table.items():
                    sub = restrict(q, stay ^ bit)
                    if sub not in child or val < child[sub]:
                        child[sub] = val
                visit(stay ^ bit, child, candidate)

        visit(survivors, full, survivors)
        self.table = result
        self.previous = latest
        self.states += len(result)
        if self.parents is not None:
            self.parents.append(parent)
        return min(result.values())

    def moves(self):
        if self.parents is None:
            raise ValueError("construct with keep=True to return a witness")
        state = min(self.table, key=self.table.get)
        out = []
        for parent in reversed(self.parents):
            state, move = parent[state]
            out.append(move)
        return out[::-1]


def solve(xs, tariff=unrounded, *, max_heads=8) -> Result:
    """Return an optimal full-history LSM witness, not just owner sets.

    For resident comparison the same witness incurs the same bill. Keeping
    the entire path is optional via Owners(..., keep=False).
    """
    xs = tuple(xs)
    solver = Owners(tariff, keep=True, max_heads=max_heads)
    prefixes = tuple(solver.push(f) for f in frames(xs))
    old, active, total, path = (), {}, 0, []
    for f, move in zip(frames(xs), solver.moves(), strict=True):
        active = {left: stored for owner, stored in active.items()
                  if (left := owner & f.latest & ~move)}
        if move:
            active[move] = f.project(move)
        assert union(active) == f.latest
        current = validate(sorted(set(active.values())), f.universe)
        for s in set(current).difference(old):
            assert f.weight(s) == f.global_weight(s)
            total += tariff(f.weight(s))
        total += len(current)
        path.append(current)
        old = current
    assert total == min(solver.table.values())
    return Result(total, prefixes, tuple(path), solver.states, solver.projections)
