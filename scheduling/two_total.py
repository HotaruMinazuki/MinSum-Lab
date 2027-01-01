"""Two nonempty batches. Exact rational discrete implementation.

The client keeps the original file, calls TwoBatch at the second nonempty
arrival and calls step once per query including that frame. Prices are the
monotone-envelope full quotes. 'merged' means to keep one file forever.
The random policy takes one uniform variate, or uses the returned cumulative
probability to defer sampling. Both paths keep a constant number of rational scalars and a clock.
"""

from fractions import Fraction as Q
from math import isqrt, factorial


def rates(theta=1, digits=12):
    """Certified upper bounds on the optimal excesses, with no binary floats."""
    th = Q(theta)
    if not (0 <= th <= 1 and digits >= 3):
        raise ValueError("start charge and precision")
    z = 10 ** (digits + 6)

    def lower_sqrt(u):
        return Q(isqrt(u.numerator * z * z // u.denominator), z)

    def up(y):
        k = 10**digits
        return Q(-(-k * y.numerator // y.denominator), k)

    d = 2 / (th + lower_sqrt(th * th + 8))
    w = lower_sqrt(5 + 4 * th)
    lo = 2 / (1 + w + Q(1, z))
    hi = 2 / (1 + w)
    e = sum(lo**j / factorial(j) for j in range(digits + 8))
    return up(d), up(1 / ((1 / hi + 1 + th) * e - 1))


class TwoBatch:
    def __init__(self, old, batch, full, theta=1, excesses=None):
        a, b, P, th = map(Q, (old, batch, full, theta))
        if not (0 <= th <= 1 and a >= 0 and 0 <= b <= P <= a + b):
            raise ValueError("incompatible prices")
        self.D, self.x = rates(th) if excesses is None else excesses
        self.base = th * a + b
        self.p = P - b
        self.price = P
        self.h = self.p
        self.day = 0
        self.merged = self.p <= self.D * self.base
        self.limit = Q(1) if not self.p else 1 - self.x
        self.initial = min(self.limit, self.x * self.base / self.p) if self.p else Q(1)
        self.prob = self.initial

    def step(self, full):
        """The deterministic action and probability of one file on this frame."""
        c = Q(full)
        if not (0 <= c <= self.price) or (not self.day and c != self.price):
            raise ValueError("expected the initial quote, then nonincreasing quotes")
        self.price = c
        self.h = min(self.h, self.day + c)
        self.day += 1
        self.merged = self.merged or self.day >= self.h
        if self.prob < self.limit:
            self.prob = (
                self.limit
                if c <= 1
                else min(self.limit, (c * self.prob + 2 * self.x) / (c - 1))
            )
        return self.merged, self.prob
