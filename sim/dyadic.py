"""Finite observations for the proved factor-5 policy.

Use the version count *after* receiving the current batch when requesting
the precision. Each nonnegative integer answer can be any integer within
one of D times the version's true current cost. Exact inputs are needed
only by the independent scoring harness, never by Controller.observe().
"""
from fractions import Fraction
from math import ceil, floor
from typing import Iterable

from .deadline import Deadline
from .model import Batch, Frame, frames, members, score, validate


def denominator(i: int, versions: int) -> int:
    """Zero-based query i. Strictly next power of two, as Ticket.Dyadic.den."""
    if i < 0 or versions < 0:
        raise ValueError("negative step or version count")
    target = 10 * (versions + 1) * (i + 1) * (i + 2)
    return 1 << target.bit_length()


def quotes(row, d, mode="floor"):
    """Synthetic source used for replay, endpoints include adversarial ties."""
    if mode == "floor":
        return tuple(floor(v*d) for v in row)
    if mode == "ceil":
        return tuple(ceil(v*d) for v in row)
    if mode == "low":
        return tuple(max(0, ceil(v*d)-1) for v in row)
    if mode == "high":
        return tuple(floor(v*d)+1 for v in row)
    raise ValueError(mode)


class Controller:
    """Price table and logical scheduler. Version IDs are consecutive from 0."""

    def __init__(self):
        self.scheduler = Deadline()
        self.prices = []
        self.grid = 1

    def width(self, added: int):
        if added < 0:
            raise ValueError("cannot remove historical IDs")
        return denominator(self.scheduler.time, len(self.prices) + added)

    def observe(self, answers, latest=None):
        """Consume current integer observations. latest is a bitmap for LSM."""
        n = len(answers)
        old = len(self.prices)
        d = self.width(n-old)
        mask = (1 << n) - 1
        if latest is None:
            latest = mask
        if not 0 <= latest <= mask:
            raise ValueError("latest refers to an absent version")
        if any(type(v) is not int or v < 0 for v in answers):
            raise ValueError("quotes must be unsigned integers")
        scale, rem = divmod(d, self.grid)
        if rem:
            raise AssertionError("old precision must divide new precision")
        self.prices = [min(a + 1, self.prices[j] * scale) if j < old else a + 1
                       for j, a in enumerate(answers)]
        self.grid = d

        def price(s):
            units = sum(self.prices[b.bit_length()-1] for b in members(s & latest))
            return Fraction(units, d)

        self.scheduler.advance(self.scheduler.time+1, (1 << n) - (1 << old), price)
        return tuple(self.scheduler.files)


class Projector:
    """Immutable logical images. Only newly created virtual sets are projected."""

    def __init__(self):
        self.images = {}

    def apply(self, f: Frame, virtual):
        self.images = {s: self.images[s] if s in self.images else f.project(s) for s in virtual}
        return validate(dict.fromkeys(s for s in self.images.values() if s), f.universe)


def simulate(xs: Iterable[Batch], mode="floor"):
    """Offline harness. Only this scoring wrapper retains the replay log."""
    trace = list(xs)
    c, project = Controller(), Projector()
    path = []
    for f in frames(trace):
        d = c.width(f.batch.bit_count())
        virtual = c.observe(quotes(f.sizes, d, mode), f.latest)
        path.append(project.apply(f, virtual))
    return score(trace, path)
