"""Five-frame deterministic policy on monotone tables with a cap on full price."""

from fractions import Fraction as Q
from sim.full_quote import ThreeFrame, scope as three_scope


def scope(W):
    return W >= 0 and W**3 + 11 * W**2 - 70 * W - 185 <= 0


def sufficient(W, x):
    return x >= 0 and all(
        2 * k * x >= W - 1
        or x * x * (W + k + 1) + x * (W + 3) >= W + k - 1
        or x * x * (W + k + 1) + k * x >= W - 1
        for k in range(1, 5)
    )


def bracket(W, digits=14):
    W = Q(W)
    if not scope(W) or digits < 1:
        raise ValueError("cap or digits")
    if W <= 1:
        return Q(0), Q(0)
    scale = 10**digits
    lo, hi = 0, scale
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if sufficient(W, Q(mid, scale)):
            hi = mid
        else:
            lo = mid
    return Q(lo, scale), Q(hi, scale)


class FiveFrame:
    """Each call receives a bit mask of new versions and a normalized price table."""

    def __init__(self, cap):
        self.cap = Q(cap)
        self.x = bracket(self.cap)[1]
        self.small = ThreeFrame(self.cap) if three_scope(self.cap) else None
        self.high = self.cap > 1 + 8 * self.x
        self.files = ()
        self.U = 0
        self.paid = []
        self.tail = 0
        self.extra = 0
        self.mode = "regular"

    def reset(self):
        self.files = (self.U,)
        self.paid = []
        self.tail = 0
        self.extra = 0
        self.mode = "regular"
        return self.files

    def step(self, new, price):
        if self.small:
            self.files = self.small.step(new, price)
            return self.files
        if new & self.U:
            raise ValueError("versions must be new")
        self.U |= new
        if not self.U:
            return ()
        P = price[self.U]
        if not 0 <= P <= self.cap:
            raise ValueError("full quote exceeds the cap")
        t = 1 + len(self.paid)
        if t == 1 and not new:
            return self.files
        if not self.files or t == 5 or (t == 4 and self.mode != "regular"):
            return self.reset()
        b = price[new] if new else Q(0)
        if P - 1 - b + self.extra <= self.x * (sum(self.paid) + b + 2 * t):
            return self.reset()
        self.tail |= new
        if t == 1:
            self.files += (new,)
            u = b
        elif t == 3 and self.mode == "three":
            # Old file, first batch and second batch are all retained so far.
            only = price[self.files[2] | new] if new else Q(0)
            u = min(price[self.tail], 1 + only)
            if u == price[self.tail]:
                self.files = (self.files[0], self.tail)
            elif new:
                self.files = (*self.files[:2], self.files[2] | new)
        elif not new:
            assert len(self.files) == 2
            u = Q(0)
        else:
            assert len(self.files) == 2
            s = price[self.tail]
            u = min(s, 1 + b)
            if t == 2 and self.high and s > 1 + b:
                if s - 1 - b <= Q(1, 3):
                    self.extra = s - 1 - b
                    self.mode = "premium"
                else:
                    self.mode = "three"
            if s <= 1 + b or (t == 2 and self.extra > 0):
                self.files = (self.files[0], self.tail)
            else:
                self.files += (new,)
        self.paid.append(u)
        return self.files
