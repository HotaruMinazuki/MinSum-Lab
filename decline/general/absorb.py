"""General Min-Sum. Absorb a boundary file when deferring it is too costly."""
from fractions import Fraction as Q

from .boundary import Intervals
from .reserve import Reserve

RATE, FUND = Q(1083, 200), Q(26181, 10000)
M = RATE/FUND
KAPPA, FLOOR, EPS = Q(4879, 2000), Q(1, 65536), Q(1, 65536)
L = RATE+FUND+M
A = L/RATE
assert 2 < FUND < 3 and M > 1
assert (3-FUND)*M <= 1
assert (FUND-1)*(3-FUND) <= FUND-2


def coefficients(eps):
    build = 1+A*(1+KAPPA*(1+eps)+eps)+(A+2)/(KAPPA-1)
    return build, L+FLOOR*build


assert max(coefficients(EPS)) < Q(101016, 10000)


class Absorb(Reserve):
    """R1 and R3, with the full table. See ABSORB.md."""

    rate, fund, extra = RATE, FUND, M-1
    kappa, floor, grant, factor = KAPPA, FLOOR, L, A

    def absorb_edge(self, gap, span, pending):
        return gap > (self.fund-2)*span+max(Q(0), (1+self.extra)*pending-span)


class AbsorbIntervals(Absorb, Intervals):
    """R1 through R3, with exact interval quotes and no feedback."""

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
