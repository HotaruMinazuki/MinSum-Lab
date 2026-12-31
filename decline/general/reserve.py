"""General Min-Sum with a reserve for each issued service interval.

The scan uses only pending mass. The potential below is an exact audit,
and is not needed to decide when to rearrange files.
"""
from fractions import Fraction as Q

from .boundary import Boundary, Intervals

RATE, FUND = Q(5399, 1000), Q(3)
EXTRA = RATE/FUND-1
KAPPA, FLOOR, EPS = Q(487, 200), Q(1, 65536), Q(1, 16384)
L = 1+RATE+FUND+EXTRA
A = L/RATE
assert FUND >= 3 and FUND*(1+EXTRA) >= RATE


def coefficients(eps):
    build = 1+A*(1+KAPPA*(1+eps)+eps)+(A+2)/(KAPPA-1)
    return build, L+FLOOR*build


assert max(coefficients(EPS)) < Q(51, 5)


def remaining_reserve(f, now, extra=EXTRA):
    """Maximum future shortfall at a knot of the piecewise linear profile."""
    knots = {now, f.end}
    for piece in f.parts:
        if piece.start >= now:
            knots.add(piece.start)
        if piece.end >= now:
            knots.add(piece.end)
    def required(u):
        pending = sum(max(0, x.end-max(u, x.start)) for x in f.parts)
        return (1+extra)*pending-(f.end-u)
    return max(required(u) for u in knots)


class Reserve(Boundary):
    """Full exact tables, R1 and R3. See RESERVE.md."""
    rate, extra, fund, kappa = RATE, EXTRA, FUND, KAPPA
    grant, factor, floor = L, A, FLOOR
    reserve_units = True

    def check_bank(self):
        rate, extra, grant, kappa = self.rate, self.extra, self.grant, self.kappa
        phi = sum(p.potential(self.now) for p in self.pools)
        protected = Q(0)
        for pool in self.pools:
            for f in pool.files:
                need = remaining_reserve(f, self.now, extra)
                if pool.crossing and f is pool.rest[0]:
                    promised = (1+extra)*pool.crossing-(pool.wake-pool.start)
                    need = max(need, promised)
                assert need >= 0
                protected += need
        H = self.H0+self.H1
        assert self.advanced+protected <= extra*H
        assert self.late+self.boundary <= self.H1
        assert self.loss+self.boundary_loss <= self.expired <= self.H0
        available = (grant-extra)*H+self.advanced+rate*self.loss
        assert self.built+self.area+phi <= available
        assert rate*self.H0 <= self.B0+self.P
        assert kappa*self.P <= self.retired <= self.B0+self.P
        assert self.paid <= self.built+self.P


class ReserveIntervals(Reserve, Intervals):
    """Exact contiguous prices under R1-R3. No quotes on empty steps."""
    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
