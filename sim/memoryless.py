"""Memoryless randomized k-component compaction, fixed additive prices.

The weighted input rows are all the algorithm sees. Row identity must be
unique, but may be arbitrarily relabeled. No order, timestamp, counters,
previous random choices or cumulative charges are passed between calls.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from random import SystemRandom

from .model import amount


@dataclass(frozen=True)
class Row:
    identity: object
    weight: Fraction | int

    def __post_init__(self):
        object.__setattr__(self, "weight", amount(self.weight))


Run = frozenset[Row]
Cover = frozenset[Run]


def mass(run: Run) -> Fraction:
    return sum((x.weight for x in run), Fraction(0))


@dataclass(frozen=True)
class Branch:
    chance: Fraction
    cover: Cover
    # Extra fields for auditing a single choice. Only cover is carried forward.
    pivot: Run | None
    charge: Fraction
    forced: int


def transitions(k: int, current: Cover, batch: Run):
    """Exact one-step distribution, including pivots with identical outputs."""
    if type(k) is not int or k < 1 or len(current) > k:
        raise ValueError("invalid capacity")
    stack = sorted(current, key=mass, reverse=True)
    weights = list(map(mass, stack))
    if any(not f for f in stack) or len(set(weights)) != len(stack):
        raise ValueError("expected reachable nonempty runs of distinct mass")
    identities = {x.identity for f in current for x in f} | {x.identity for x in batch}
    if len(identities) != sum(map(len, current)) + len(batch):
        raise ValueError("row identities must be distinct")
    if not batch:
        return (Branch(Fraction(1), current, None, Fraction(0), 0),)
    m = len(stack)
    if m < k:
        options = [(m, Fraction(1))]
    elif not weights[-1]:
        options = [(m - 1, Fraction(1))]
    else:
        rates = [1 / z for z in weights]
        normalizer = sum(rates)
        options = [(i, v / normalizer) for i, v in enumerate(rates)]
    result = []
    for pos, chance in options:
        first = pos
        charge = mass(batch) + sum(weights[first:])
        while first and weights[first - 1] <= charge:
            first -= 1
            charge += weights[first]
        output = batch.union(*stack[first:])
        after = frozenset([*stack[:first], output])
        result.append(Branch(chance, after, stack[pos] if pos < m else None,
                             charge, pos - first))
    return tuple(result)


def step(k: int, current: Cover, batch: Run, *, random_below=None) -> Cover:
    """Sample using fresh unbiased integers. No modulo reduction or float ties."""
    choices = transitions(k, current, batch)
    if len(choices) == 1:
        return choices[0].cover
    den = lcm(*(e.chance.denominator for e in choices))
    draw = (SystemRandom().randrange if random_below is None else random_below)(den)
    if not 0 <= draw < den:
        raise ValueError("draw outside range")
    for branch in choices:
        draw -= int(branch.chance * den)
        if draw < 0:
            return branch.cover
    raise AssertionError("missing probability mass")
