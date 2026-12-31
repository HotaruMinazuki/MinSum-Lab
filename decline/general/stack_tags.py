"""Translate arbitrary General prices to a stack of fresh LSM keys.

One new key per nonempty frame, any removals are a suffix of the live keys.
All files use integer masks. See STACK_TAGS.md for the two path maps.
"""
from dataclasses import dataclass
from fractions import Fraction as Q

from sim.general import envelope
from sim.model import KV, amount, frames, union, validate


@dataclass(frozen=True)
class Tag:
    bit: int       # position of the fresh version in the LSM stream
    duty: int      # consecutive whole original batches
    fee: Q         # frozen birth price

    @property
    def first(self):
        return self.duty & -self.duty


class StackTags:
    def __init__(self, kappa=2, *, check=True):
        self.kappa = Q(amount(kappa))
        if self.kappa <= 1:
            raise ValueError("use a threshold strictly above one")
        self.check = check
        self.raw = self.c = self.real = ()
        self.live = ()
        self.images = {}
        self.universe = self.n = 0
        self.birth = self.removed = self.new_fees = Q(0)

    def advance(self, prices):
        """Consume one complete General row and return its LSM operations."""
        self.raw, self.c, self.real = envelope(prices, self.raw, self.check)
        size = len(self.raw)-1
        self.batch = batch = self.universe ^ size
        self.fresh = None
        if not batch:
            return ()
        duty, bill, cut = 0, Q(0), len(self.live)
        for j in range(len(self.live)-1, -1, -1):
            x = self.live[j]
            duty |= x.duty
            bill += x.fee
            if bill > self.kappa*self.c[duty]:
                cut = j
        erase = self.live[cut:]
        duty = union(x.duty for x in erase) | batch
        ops = [KV.delete(x.bit, 0) for x in reversed(erase)]
        self.n += len(erase)
        tag = Tag(1 << self.n, duty, Q(self.c[duty]))
        self.fresh = tag
        self.n += 1
        self.birth += self.c[batch]
        self.removed += sum(x.fee for x in erase)
        self.new_fees += tag.fee
        self.live = self.live[:cut]+(tag,)
        self.universe = size
        assert self.new_fees <= self.birth+self.removed/self.kappa
        assert self.removed <= self.new_fees
        assert sum(x.duty for x in self.live) == union(x.duty for x in self.live) == size
        return tuple(ops)+(KV(tag.bit, tag.fee),)

    def feed(self, rows):
        for row in rows:
            yield self.advance(row)

    def project(self, frame, files):
        """Map an arbitrary current LSM cover back. Retained images are frozen."""
        assert frame.universe == (1 << self.n)-1
        files = validate(files, frame.universe)
        images = {}
        for f in files:
            if f in self.images:
                images[f] = self.images[f]
                continue
            duty = union(x.duty for x in self.live if x.bit & f)
            images[f] = self.real[duty] if duty else 0
            if duty:
                assert self.raw[images[f]] <= frame.weight(f)
        self.images = images
        return validate(sorted(set(images.values())-{0}), self.universe)


def adapt(rows, lsm, kappa=2, *, check=True):
    """Yield General covers. The LSM policy has a next_frame(frame) method."""
    tags = StackTags(kappa, check=check)
    for frame in frames(tags.feed(rows)):
        yield tags.project(frame, lsm.next_frame(frame))
