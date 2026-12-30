"""Exact deterministic controller against an adversary with one interruption.

See scheduling/two_arrivals.md. Static weights only. Arrival 3 while still
waiting for a full component is outside this adversarial game.
"""
from fractions import Fraction

from .model import union


class ThirdArrival(ValueError):
    """The trace is outside the restricted game for this policy."""


def enough(budget, cost):
    """budget / sqrt(2) >= cost, for exact nonnegative inputs."""
    return budget*budget >= 2*cost*cost


def competitive(online, offline):
    return online <= offline or (online-offline)**2 <= 2*offline**2


class TwoArrivals:
    def __init__(self):
        self.old = self.first = self.second = 0
        self.entered = self.interrupted = 0
        self.pair_at = self.full_at = 0
        self.early = False
        self.events = []

    def finish(self, now, mode):
        self.events.append((now, mode))
        self.old |= self.first | self.second
        self.first = self.second = 0
        return (self.old,)

    def step(self, t, batch, cover, weight):
        if union(cover) != self.old | self.first | self.second:
            raise ValueError("policy state does not match preceding cover")
        if not self.old:
            if not batch:
                return ()
            self.old = batch
            return (self.old,)
        if batch:
            if self.second:
                raise ThirdArrival(f"third nonempty batch at step {t}")
            W = weight(self.old)
            if not self.first:
                w = weight(batch)
                self.first, self.entered = batch, t
                if enough(w, W):
                    return self.finish(t, "first-now")
                self.full_at = W
            else:
                u, v = weight(self.first), weight(batch)
                elapsed = t - self.entered
                assert elapsed < W
                self.second, self.interrupted = batch, t
                g, a = W + u, min(W, u)
                p = u + v + 2*elapsed
                if enough(p, g):
                    return self.finish(t, "second-now")
                self.full_at = g - min(u, W-elapsed)
                self.early = enough(p, a)
                self.pair_at = 0 if self.early else Fraction(a, 5)
                self.events.append((t, "pair-now" if self.early else "pair-later"))
        if not self.first:
            return (self.old,)
        if not self.second:
            if t-self.entered+1 >= self.full_at:
                return self.finish(t, "first-wait")
            return self.old, self.first
        age = t-self.interrupted+1
        if age >= self.full_at:
            return self.finish(t, "second-wait")
        if age < self.pair_at:
            return self.old, self.first, self.second
        if weight(self.old) < weight(self.first):
            return self.first, self.old | self.second
        return self.old, self.first | self.second
