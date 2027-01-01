"""Small-cap policy, restart arithmetic, and fixed-horizon report bounds."""

from fractions import Fraction as Q
from math import ceil


def scope(W):
    return W >= 0 and W**3 + 7 * W**2 - 29 * W - 51 <= 0


def enough(W, x):
    """An exact decision for both threshold conditions."""
    return (
        x >= 0
        and (2 * x >= W - 1 or x * (x * (W + 2) + W + 3) >= W)
        and (4 * x >= W - 1 or x * (x + 1) * (W + 3) >= W + 1 or x * (x * (W + 3) + 2) >= W - 1)
    )


def bracket(cap, digits=14):
    w = Q(cap)
    if not scope(w) or digits < 1:
        raise ValueError("outside the three-frame range")
    if w <= 1:
        return Q(0), Q(0)
    a, b = 0, 10**digits
    while a + 1 < b:
        m = (a + b) // 2
        if enough(w, Q(m, 10**digits)):
            b = m
        else:
            a = m
    return Q(a, 10**digits), Q(b, 10**digits)


class ThreeFrame:
    """Use a monotone price table for the actual universe of versions.
    The table's keys and file masks are bit sets of record versions."""

    def __init__(self, cap, rate=None):
        self.cap = Q(cap)
        self.x = bracket(self.cap)[1] if rate is None else Q(rate)
        if not scope(self.cap) or not enough(self.cap, self.x):
            raise ValueError("invalid bound")
        self.files = ()
        self.universe = 0
        self.phase = 0
        self.b = Q(0)
        self.first = 0

    def step(self, new, price):
        if new & self.universe:
            raise ValueError("expected disjoint versions")
        self.universe |= new
        P = price[self.universe]
        if not 0 <= P <= self.cap:
            raise ValueError("cap exceeded")
        if not self.universe:
            return ()
        d = price[new] if new else 0
        if not self.phase:
            if not new:
                return self.files
            if P + 1 > (1 + self.x) * (d + 2):
                self.b = d
                self.first = new
                self.files += (new,)
                self.phase = 1
                return self.files
        elif self.phase == 1:
            if P > 1 + self.x * (self.b + 4) + (1 + self.x) * d:
                if new:
                    if price[self.first | new] <= d + 1:
                        self.files = (self.files[0], self.first | new)
                    else:
                        self.files += (new,)
                self.phase = 2
                return self.files
        self.files = (self.universe,)
        self.phase = 0
        return self.files


def restart_points(births, K, j):
    """0-based starts for one residue. Input begins with a nonempty frame."""
    if not (K > 0 and 0 <= j < K):
        raise ValueError("residue")
    S = Q(0)
    nxt = 1 << j
    for pos, b in enumerate(births):
        S += 1 + b
        if pos == 0 or S >= nxt:
            while S >= nxt:
                nxt <<= K
            yield pos, 2 + ceil((1 << K) * S)


def capped_budget(cap, eps):
    """The block length for the cap-preserving approximation."""
    W, e = Q(cap), Q(eps)
    if W < 0 or e <= 0:
        raise ValueError("arguments")
    return max(1, ceil(3 * (1 + W) ** 2 / e))
