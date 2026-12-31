"""An exact policy for the two-arrival game with equal positive batch mass."""
from fractions import Fraction as F

from .model import union
from .two_arrivals import ThirdArrival


class EqualWait:
    """Use only after checking the hypotheses in research/EQUAL_WAIT.md."""

    def __init__(self):
        self.unit = None
        self.n = self.old = self.first = self.second = 0
        self.start = self.interrupted = 0
        self.special = False
        self.events = []

    def finish(self, t, why):
        self.events.append((t, why))
        self.old |= self.first | self.second
        self.n += self.u + self.v
        self.first = self.second = 0
        self.special = False
        return (self.old,)

    def step(self, t, batch, cover, weight):
        if union(cover) != self.old | self.first | self.second:
            raise ValueError("inconsistent previous cover")
        mass = weight(batch) if batch else 0
        if mass:
            if self.unit is None:
                self.unit = F(mass)
            elif self.unit != mass:
                raise ValueError("unequal positive batch masses")
        if not self.n:
            self.old |= batch
            self.n = int(bool(mass))
            return (self.old,) if self.old else ()
        if self.n == 1:
            if mass:
                self.old |= batch | self.first
                self.first = 0
                self.n, self.special = 2, True
                self.events.append((t, "second-positive"))
                return (self.old,)
            if batch:
                self.first |= batch
                self.start = t
                self.u = self.v = 0
            if not self.first:
                return (self.old,)
            if t-self.start+1 >= self.unit:
                return self.finish(t, "early-zero")
            return self.old, self.first
        if batch:
            if self.second:
                raise ThirdArrival("a third arrival before the next full merge")
            if not self.first:
                self.start, self.first = t, batch
                self.u, self.v = int(bool(mass)), 0
                self.full_at = 1 if self.special else self.n
            else:
                self.interrupted, self.second = t, batch
                self.v = int(bool(mass))
                wait = F(t-self.start)/self.unit
                assert wait < self.full_at
                g = self.n + self.u
                if self.special:
                    h = min(2-wait, g-1)
                    self.full_at = max(F(g, 2), g-h)
                    self.pair_at = F(1, 4) if self.u and not self.v else 0
                else:
                    self.full_at = g-min(self.u, self.n-wait)
                    self.pair_at = F(1, 3) if self.u and not self.v and 2*wait < 1 else 0
                self.events.append((t, ("special" if self.special else "ordinary")
                                    + ("-defer" if self.pair_at else "-pair")))
        if not self.first:
            return (self.old,)
        if not self.second:
            if t-self.start+1 >= self.unit*self.full_at:
                return self.finish(t, "special-one" if self.special else "ordinary-one")
            return self.old, self.first
        age = F(t-self.interrupted+1)/self.unit
        if age >= self.full_at:
            return self.finish(t, "special-two" if self.special else "ordinary-two")
        if age < self.pair_at:
            return self.old, self.first, self.second
        return self.old, self.first | self.second
