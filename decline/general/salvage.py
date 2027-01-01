"""Reuse completed services and free reserves when a younger pool is retired.

See SALVAGE.md. These receipts end just before the screening frame. No
subsequent restoration can claim a service of a retired ordinary block.
"""

from fractions import Fraction as Q
from .carry import C, FUND, EPS, FLOOR, a, b, reserve
from .lazy import LazyMeasured
from .prefix import size, split
from .restore import RestoreIntervals

RATE = Q("4.3172")
KAPPA = Q("1.9455")
TAG = Q("1.3595")
M = RATE / FUND
L = RATE + FUND + M
A = L / RATE
assert 0 < a < 1 and M > 1 and 1 - a <= a * b
assert (1 / b - a) * M <= C <= FUND / (FUND + 1)
assert 1 < TAG < min(A, KAPPA) and TAG <= KAPPA - 1 + 1 / FUND


def coefficients(eps):
    per = (1 + A - TAG) / (KAPPA - 1)
    assert per * (TAG - 1) <= A - TAG
    cb = 1 + A + per + A * (KAPPA * (1 + eps) + eps)
    return cb, L + FLOOR * cb


assert max(coefficients(EPS)) < Q("8.52")


class SalvageIntervals(RestoreIntervals):
    rate, extra, kappa, grant, factor = RATE, M - 1, KAPPA, L, A
    packet_factor = TAG

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
        self.earned = self.returned = Q(0)

    def check_bank(self):
        super().check_bank()
        income = self.grant * (self.H0 + self.H1) + self.rate * (self.loss + self.boundary_loss)
        assert self.built + self.area + self.calendar_balance() + self.returned <= income

    def mark(self, target, young, removed, suffix, price):
        RATE, M, KAPPA, TAG = self.rate, 1 + self.extra, self.kappa, self.packet_factor
        local = sum(self.c[b] for b in self.local(target) & removed)
        prior = sum(x.load for x in self.marked.get(target.packet, ()))
        dropped = sum(x.load for p in young for x in self.marked.get(p.packet, ()))
        z = sum(self.c[p.packet] for p in [target, *young] if p.packet)
        y = sum(self.c[b] for p in young for b in self.local(p))
        assert local + y + prior + dropped > KAPPA * price

        finished = upcoming = Q(0)
        assert self.t == self.now
        for pool in young:
            bank = pool.potential(self.now)
            cost = Q(0)
            for file in pool.files:
                done, future = split(file.parts, self.now)
                assert all(x.issued < self.t and x.end <= self.now for x in done)
                self.transfers.extend(
                    (x.block, x.issued, self.t - 1, x.start, x.end) for x in done
                )
                finished += size(done)
                u = size(future)
                upcoming += u
                zf = reserve(file, self.now, self.extra)
                assert M * u <= file.end - self.now + zf
                bank += zf
                cost += M * u
                self.stats["prior_windows"] += len(done)
                self.stats["unused_windows"] += len(future)
            assert cost <= bank
        assert RATE * (finished + upcoming) == y
        self.earned += RATE * finished
        self.returned += M * upcoming

        super().mark(target, young, removed, suffix, price)
        w = sum(x.load for x in self.marked[suffix])
        slack = y + z - (min(price, y + z) if young else 0)
        assert w + dropped + slack + y / FUND >= TAG * price
        self.stats["used_refund"] += int(w + dropped + slack < TAG * price)
        self.note_discount(w, dropped, slack, y, price)

    def note_discount(self, w, dropped, slack, y, price):
        """Hook for discounted pressure on pending parts."""

    def check_discounts(self):
        live = sum(self.c[z] for z in self.marked)
        assert set(self.marked) == {p.packet for p in self.pools if p.packet}
        assert RATE * self.H0 == self.B0 + self.P - self.dead - live
        idle = self.retired - self.remote - RATE * (self.loss + self.boundary_loss)
        saved = self.remote + self.dead - self.packet_write
        held = sum(e.load for group in self.marked.values() for e in group)
        assert held <= TAG * live
        assert self.returned + self.earned / FUND == self.remote / FUND
        assert (
            TAG * (self.P - self.dead)
            <= idle + saved + A * self.matched + held + self.remote / FUND
        )
        h = self.H1 + (self.matched + self.earned) / RATE
        cb, _ = coefficients(self.eps)
        assert (
            self.cost_upper
            <= (1 + A) * self.B0 + (1 + A - TAG) * self.P - (A - TAG) * self.dead + L * h
            <= (cb - A * (self.kappa * (1 + self.eps) + self.eps)) * self.B0 + L * h
        )

    def with_transfers(self):
        view = super().with_transfers()
        view.H1 += self.earned / RATE
        return view


class SalvageMeasured(LazyMeasured, SalvageIntervals):
    pass
