"""Discount the load on a packet while retaining a longer prefix.

The same restored block stays at the reduced rate until this screening
pass ends. The comparison view pays for all such restorations explicitly.
"""

from collections import defaultdict
from fractions import Fraction as Q
from copy import copy
from .carry import C, FUND, EPS, FLOOR, a, b
from .lazy import LazyMeasured
from .salvage import SalvageIntervals

RATE = Q("4.277")
KAPPA = Q("2.14")
TAG = Q("1.554")
WEIGHT = Q(5, 6)
M = RATE / FUND
L = RATE + FUND + M
A = L / RATE
J = (1 + A - TAG) / (KAPPA - 1)
assert 0 < a < 1 and M > 1 and 1 - a <= a * b
assert (1 / b - a) * M <= C <= FUND / (FUND + 1)
assert 1 < WEIGHT * TAG < TAG < min(A * WEIGHT, KAPPA)
assert TAG <= KAPPA - 1 + 1 / FUND
assert J * (WEIGHT * TAG - 1) <= A - TAG
assert (A + J) * (1 - WEIGHT) * TAG <= 1


def coefficients(eps):
    cb = 1 + A + J + A * (KAPPA * (1 + eps) + eps)
    return cb, L + FLOOR * cb


assert max(coefficients(EPS)) < Q("8.46315")


def reduced(window):
    b, i, j, s, t = window
    return b, i, j, s, s + WEIGHT * (t - s)


class ThinIntervals(SalvageIntervals):
    rate, extra, kappa, grant, factor = RATE, M - 1, KAPPA, L, A
    packet_factor, mark_weight = TAG, WEIGHT

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
        self.revived = defaultdict(list)
        self.last = Q(0)
        self.shrink = Q(0)
        self.checked = 0

    def note_restoration(self, entry):
        self.revived[entry.block].append(self.t)
        self.last += entry.price

    def snapshot(self, ordered):
        raw = super().snapshot(ordered)
        shaded = {x.block for group in self.marked.values() for x in group}
        return {
            x: (
                WEIGHT * w
                if x in shaded or (x in self.revived and self.revived[x][-1] == self.t)
                else w
            )
            for x, w in raw.items()
        }

    def note_discount(self, w, dropped, slack, y, price):
        assert w + dropped + slack + y / FUND >= TAG * price + self.last / TAG
        self.last = Q(0)

    def owes(self, receipt):
        block, i, j, _, _ = receipt
        return any(i < t <= j for t in self.revived.get(block, ()))

    def check_discounts(self):
        live = sum(self.c[z] for z in self.marked)
        assert set(self.marked) == {p.packet for p in self.pools if p.packet}
        assert RATE * self.H0 == self.B0 + self.P - self.dead - live
        idle = self.retired - self.remote - RATE * (self.loss + self.boundary_loss)
        saved = self.remote + self.dead - self.packet_write
        held = sum(e.load for group in self.marked.values() for e in group)
        assert held <= TAG * live and not self.last
        assert self.returned + self.earned / FUND == self.remote / FUND
        assert TAG * (self.P - self.dead) + self.restored / TAG <= (
            idle + saved + A * WEIGHT * self.matched + held + self.remote / FUND
        )
        debt = (1 - WEIGHT) * self.restored
        assert KAPPA * self.P <= self.retired + WEIGHT * TAG * self.dead + debt
        for window in self.receipts[self.checked :]:
            if self.owes(window):
                self.shrink += (1 - WEIGHT) * (window[4] - window[3])
                self.stats["discounted_receipt"] += 1
        self.checked = len(self.receipts)
        assert RATE * self.shrink <= debt
        h = self.H1 - self.shrink + WEIGHT * (self.matched + self.earned) / RATE
        assert (
            self.cost_upper
            <= (
                (1 + A) * self.B0
                + (1 + A - TAG) * self.P
                - (A - TAG) * self.dead
                + A * debt
                - self.restored / TAG
                + L * h
            )
            <= (1 + A + J) * self.B0 + L * h
        )

    def with_transfers(self):
        view = copy(self)
        view.receipts = [reduced(x) if self.owes(x) else x for x in self.receipts]
        view.receipts.extend(map(reduced, self.transfers))
        view.H1 = self.H1 - self.shrink + WEIGHT * (self.matched + self.earned) / RATE
        assert view.H1 == sum((t - s for _, _, _, s, t in view.receipts), Q(0))
        return view


class ThinMeasured(LazyMeasured, ThinIntervals):
    pass
