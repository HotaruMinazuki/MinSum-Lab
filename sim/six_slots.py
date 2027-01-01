"""Six-file controller for arbitrary fixed weights. See research/SIX_SLOTS.md."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

from .hard_random import exp_below
from .three_slots import HistoryReset, ThreeSlots, fee, layers


def lines(*values):
    """(slope, intercept) pairs in thousandths."""
    assert len(values) % 2 == 0
    return tuple((F(a, 1000), F(b, 1000)) for a, b in zip(values[::2], values[1::2]))


LINES = {
    3: lines(550, 106, 400, 200, 270, 312, 160, 450, 110, 535,
             70, 628, 40, 720, 25, 783, 10, 876, 5, 925),
    4: lines(600, 95, 400, 247, 320, 337, 250, 432, 200, 514, 150, 622,
             100, 762, 60, 887, 40, 982, 28, 1055, 18, 1129, 12, 1188),
    5: lines(200, 640, 80, 1013, 40, 1236),
    6: (),
}
# Windows used by both real and rational parameter proofs.
WINDOW = {
    2: (F("1.58197"), F("1.58198")),
    3: (F("1.99133"), F("1.99134")),
    4: (F("2.30615"), F("2.30616")),
    5: (F("2.56137"), F("2.56139")),
    6: (F("2.77565"), F("2.77566")),
}


def cap(j, b, mass, w):
    """Homogeneous version w B_j(mass/w)."""
    if j == 2:
        return min(mass, b*fee(mass, w))
    return min(mass, b*w, *(v*mass+a*w for v, a in LINES[j]))


@dataclass(frozen=True)
class Curved(HistoryReset):
    k: int
    charge_limit = staticmethod(cap)

    def saving(self, prefix, progress, t, z):
        K = prefix[t]
        w = prefix[t+1]-K
        budget = self.charge_limit(self.k, self.birth, K, w)
        # Refined adds q*w back. This adjustment can have either sign.
        if K*(1-z) <= budget:
            return budget-self.growth*w
        b = self.birth-self.growth

        def charge(a):
            return self.charge_limit(self.k-1, b, K-prefix[a+1], w) if a < t else F(0)

        last = charge(0)
        intercept = K*z+budget-last
        slope = F(0)
        events = []
        for a in range(1, t+1):
            value = charge(a)
            drop = last-value
            last = value
            if drop:
                past = progress[t]-progress[a]
                slope += drop
                intercept += drop*past
                events.append((1-past, drop))
        # The child charge is at most K - first positive weight.
        assert slope < K
        for edge, drop in events:
            if intercept <= (K-slope)*edge:
                break
            intercept += drop*edge
            slope -= drop
        x = intercept/(K-slope)
        assert z <= x < 1
        return K*(x-z)-self.growth*w


def parameters(digits=12):
    if type(digits) is not int or digits < 9:
        raise ValueError("use at least nine decimal places")
    lv = layers(digits)
    scale = 10**digits
    for j in range(4, 7):
        c = lv[-1].cost
        q = F(ceil(scale*c/(exp_below(c, 2*digits+8)-1)), scale)
        lv += (HistoryReset(c+q, c+q-1, q/c, q),)
    for j in range(2, 7):
        lo, hi = WINDOW[j]
        assert lo <= lv[j].cost <= hi
    return lv[:3]+tuple(Curved(t.cost, t.birth, t.beta, t.growth, j)
                        for j, t in enumerate(lv[3:], 3))


class SixSlots(ThreeSlots):
    def __init__(self, rng=None, digits=12):
        super().__init__(rng, _k=6, _lv=parameters(digits))
