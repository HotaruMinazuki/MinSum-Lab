"""Finite-precision cold-block controller. See research/FILE_COUNT.md.

Version IDs start at zero. A file handle is a positive integer whose
set bits identify a whole virtual group. Reuse can give a physical file a
new handle. The controller sees only the newly inserted keys and a callable
for current-version prices. Its integer masks and schedules can grow with
the history. This is a reference implementation for exact comparisons.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import isqrt
from typing import Callable, Iterable

from .measured import Measured, precision, quote as price_quote
from .model import Number, amount


def quote(price: Number, grid: int, *, upper: bool = False, standard=True) -> int:
    """Use unscaled prices for standard rounding, the broad rate otherwise."""
    if type(grid) is not int or grid <= 0:
        raise ValueError("the grid must be a positive integer")
    if standard:
        return price_quote(price, grid, fixed=True, upper=upper)
    v = amount(price)
    x = grid*v.numerator
    return (isqrt(17*x*x) - x)//(2*v.denominator) + int(upper and x > 0)


def within_bound(online: Number, offline: Number) -> bool:
    """Compare against (11+sqrt(17))/2 without floating point arithmetic."""
    diff = 2*amount(online) - 11*amount(offline)
    return diff <= 0 or diff*diff <= 17*offline*offline


@dataclass(frozen=True, slots=True)
class Output:
    target: int
    stored: int
    reuse: int = 0
    sources: tuple[int, ...] = ()
    batch: bool = False


class Cold:
    """Quote the live versions, schedule, and emit an immutable-file transition."""

    def __init__(self, *, standard=True):
        """Standard covers ceil(z) and max(1,ceil(z)). False is the broad tariff."""
        self.standard = standard
        self.policy = Measured()
        self.directory = {}
        self.files = {}
        self.latest = 0

    def step(self, keys: Iterable[int | str], price: Callable[[int], Number],
             *, upper: bool = False) -> tuple[Output, ...]:
        """Supply a price in blocks for each current version, including markers.

        keys orders new versions from oldest to newest. price receives a
        zero-based version ID. It must never increase while that ID is current.
        Use an empty keys tuple for a query without an insertion.
        """
        keys = tuple(keys)
        count = len(self.policy.weights)
        total = count + len(keys)
        grid = precision(self.policy.steps+1, total)
        directory = self.directory.copy()
        for i, key in enumerate(keys, count):
            if type(key) not in (str, int):
                raise TypeError("keys must be strings or integers")
            directory[key] = i
        latest = 0
        prices = [0]*total
        for i in directory.values():
            latest |= 1 << i
            prices[i] = quote(price(i), grid, upper=upper, standard=self.standard)
        batch = (1 << total) - (1 << count)
        virtual = self.policy.observe(batch, prices)
        outputs = []
        for target in virtual:
            live = target & latest
            if not live:
                continue
            if target in self.files:
                outputs.append(Output(target, self.files[target], target))
                continue
            sources = tuple(f for f in self.files if f & live)
            stored = live.bit_count()
            # A surviving old payload equal to all the new heads can be
            # handed down unchanged even when its virtual group grows.
            if (len(sources)==1 and self.files[sources[0]]==stored
                    and live & ~sources[0] == 0):
                outputs.append(Output(target, stored, sources[0]))
            else:
                outputs.append(Output(target, stored, 0, sources, bool(batch & live)))
        self.files = {p.target: p.stored for p in outputs}
        self.directory = directory
        self.latest = latest
        return tuple(outputs)
