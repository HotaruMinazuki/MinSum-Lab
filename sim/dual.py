"""Exact online dual of the unrestricted base Min-Sum problem.

Time t reveals only the next static batch. Every prefix ends with an optimal
dual even if t is an empty batch. See DUAL.md for the proof.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable

from .model import Batch, Decay, KV, Number, amount, unpack


@dataclass(frozen=True, slots=True)
class DualStep:
    t: int
    value: Number            # Full OPT of this prefix
    increment: Number        # Difference in full OPT since the last step
    y: tuple[Number, ...]    # One charge per nonempty batch
    roots: tuple[int, ...]   # Largest optimal root of each suffix, zero-based
    potential: tuple[Number, ...]  # D_i(t) = F(i,t) - F(i+1,t)


class OnlineDual:
    """Incremental mixed-difference DP. Use a fresh object per trajectory.

    Each call gets either None (no insertion) or one nonnegative batch total.
    A numeric 0 is an insertion. Public arrays index nonempty batches from 0.
    """
    def __init__(self, *, fast=True):
        self.fast = fast
        self.t = 0
        self.birth = []
        self.W = [0]
        self.left = []
        self.F = (0,)
        self.roots = ()
        self.scans = 0

    def step(self, value: Number | str | None) -> DualStep:
        w = None if value is None else amount(value)
        self.t += 1
        if w is not None:
            self.left.append(self.F)
            self.W.append(self.W[-1] + w)
            self.birth.append(self.t)
        n = len(self.birth)
        col, roots = [0] * (n + 1), [0] * n
        for i in range(n - 1, -1, -1):
            lo, hi = i, n - 1
            if self.fast:
                if i < len(self.roots):
                    lo = self.roots[i]
                if i + 1 < n:
                    hi = roots[i + 1]
            if hi < lo:
                raise AssertionError("invalid monotone-root bracket")
            self.scans += hi - lo + 1
            for j in range(lo, hi + 1):
                cost = (self.left[j][i] + self.W[j + 1] - self.W[i]
                        + self.t - self.birth[j] + 1 + col[j + 1])
                if j == lo or cost <= col[i]:
                    col[i], roots[i] = cost, j
        prev = self.F + (0,) if w is not None else self.F
        d = tuple(col[i] - col[i + 1] for i in range(n))
        y = tuple(d[i] + prev[i + 1] - prev[i] for i in range(n))
        self.F, self.roots = tuple(col), tuple(roots)
        return DualStep(self.t, col[0], col[0] - prev[0], y, self.roots, d)


def dual_rows(xs: Iterable[Batch], *, fast=True):
    """Emit one row per input step, split into record versions exactly.

    Inside a positive-weight batch, distribute its charge proportionally.
    Inside an all-zero batch, choose the first version deterministically.
    """
    oracle, shares = OnlineDual(fast=fast), []
    for raw in xs:
        batch = unpack(raw)
        if any(isinstance(x, (KV, Decay)) for x in batch):
            raise ValueError("this exact dual is for the static base model")
        total = sum(batch) if batch else None
        if batch:
            if len(batch) == 1:
                shares.append((1,))
            elif total:
                shares.append(tuple(Fraction(v, total) for v in batch))
            else:
                shares.append((1,) + (0,) * (len(batch) - 1))
        step = oracle.step(total)
        yield tuple(charge * share for charge, split in zip(step.y, shares, strict=True)
                    for share in split)


def greedy_rows(xs: Iterable[Batch]):
    """Independent slow formulation: newest eligible batch first, no tree DP.

    Reference implementation uses one record per nonempty batch. Repeated
    slack scans deliberately favor straightforward cross-checks over speed.
    """
    prices, births, paid, before = [], [], [], []
    for t, raw in enumerate(xs):
        batch = unpack(raw)
        if batch:
            if len(batch) != 1 or isinstance(batch[0], (KV, Decay)):
                raise ValueError("greedy_rows expects single-record static batches")
            prices.append(batch[0])
            births.append(t)
            paid.append(0)
        prior = tuple(paid)
        before.append(prior)
        for i in range(len(paid) - 1, -1, -1):
            room = None
            for a in range(births[i], t + 1):
                spent = sum(max(0, paid[j] - start - prices[j])
                            for j, start in enumerate(before[a]))
                left = (t - a + 1) - spent + max(0, prices[i] + before[a][i] - paid[i])
                if room is None or left < room:
                    room = left
            paid[i] += room
        yield tuple(v - u for v, u in zip(paid, prior, strict=True))
