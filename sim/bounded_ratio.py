"""Bounded-ratio hard capacity. Positive-weight count determines the switch."""
from __future__ import annotations

from fractions import Fraction as F
from math import ceil
from random import SystemRandom

from .hard_random import Layer, RandomK
from .pascal import Pascal, volume
from .model import amount, validate_k


def refined_layers(k):
    """Rational upper envelopes for the recurrence c/(1-exp(-c)).

    Each new cost rounds up by at most 2/k^3. The price-growth charge
    per level is one. beta = delta/c with delta <= 1.
    """
    validate_k(k)
    if k is None:
        raise ValueError("capacity required")
    scale = k**3
    lv = [None, Layer(F(1), F(), F(), F())]
    while len(lv) <= k:
        c = lv[-1].cost
        n, term, lo = 0, F(1), F(1)
        while True:
            n += 1
            term *= c/n
            lo += term
            if n+2 <= c:
                continue
            hi = lo + (term*c/(n+1))/(1-c/(n+2))
            upper, lower = c/(lo-1), c/(hi-1)
            if (upper-lower)*scale <= 1:
                break
        delta = F(ceil(scale*upper), scale)
        assert lower <= upper <= delta <= lower+F(2, scale)
        assert 0 < delta <= 1
        lv.append(Layer(c+delta, lv[-1].birth+1, delta/c, F(1)))
    return tuple(lv)


class BoundedRatio:
    """One pass with an optional replay of *past* data, never of the future.

    The proof uses independent uniform randomness, not the seeded reproducible
    generator used in tests. The threshold depends only on k and private coins.
    """
    def __init__(self, k, rng=None):
        validate_k(k)
        if k is None:
            raise ValueError("capacity required")
        self.k = k
        self.rng = SystemRandom() if rng is None else rng
        self.limit = 0 if k < 3 else volume(k, k*k) << self.rng.randrange(k)
        self.before = Pascal(k, archive=True) if k > 1 else None
        self.after = None
        self.log = []
        self.positives = 0

    def step(self, t, batch, cover, weight):
        w = amount(weight(batch))
        self.positives += int(w > 0)
        if self.after is not None:
            return self.after.emit(batch, w)
        if self.k >= 3 and self.positives <= self.limit:
            if batch:
                self.log.append((batch, w))
            return self.before.step(t, batch, cover, weight)
        self.after = RandomK(self.k, self.rng, layers=refined_layers(self.k))
        for past, value in self.log:
            self.after.emit(past, value)
        self.log.clear()
        return self.after.emit(batch, w)
