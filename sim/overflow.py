"""On overflow only, advance the whole-file service clock.

This is an executable proof audit. It stores historical events and tests
every putative column lifetime for every prefix. It is not a throughput
benchmark. Only the final snapshot of step() is a published hard-k state.
"""
from __future__ import annotations

from fractions import Fraction as Q

from credit.five import mass
from credit.whole import Whole
from .model import Frame, validate, validate_k


class Overflow(Whole):
    """The comparator's capacity h is never supplied."""

    def __init__(self, k: int):
        if not __debug__:
            raise RuntimeError("enable assertions to audit the service ledger")
        if k is None:
            raise ValueError("a finite file limit is required")
        validate_k(k)
        super().__init__()
        self.k = k
        self.ends = [Q()]
        self.income = self.loss = self.published = Q()
        self.mapping = {}
        self.last = frozenset()
        self.constant = True

    def _check_prices(self):
        # Pay only for elapsed intervals, even if a ticket is live at the end.
        lo, hi = self.ends[-2:]
        price = [Q()] * len(self.row)
        deficit = self.loss
        served = Q()
        for a in self.events:
            duration = min(hi, a.end) - max(lo, a.pay)
            if duration <= 0:
                continue
            served += duration
            for x in a.positive:
                price[x] += self.row[x] * duration / a.w
            self.loss += duration * (a.w - mass(a.positive, self.row)) / a.w
        for x, start, end in self.zero_periods:
            duration = max(Q(), min(hi, hi if end is None else end) - max(lo, start))
            price[x] += duration
            self.zero_paid += duration
            served += duration
        assert served == sum(price) + self.loss - deficit
        assert served >= (self.k + 1) * (hi - lo)
        assert self.loss <= self.source
        self.income += sum(price)
        self.y.append(price)
        # Max over all choices of the nonempty underlying subset of a
        # column, including redundant rows. Drop negative contributions.
        paid = [Q()] * len(self.row)
        for j in reversed(range(len(self.rows))):
            excess = Q()
            for x, now in enumerate(self.rows[j]):
                paid[x] += self.y[j][x]
                available = now if self.birth[x] < j else Q()
                excess += max(0, paid[x] - available)
            assert excess <= hi - self.ends[j]
            self.stats["column_intervals"] += 1
        assert self.issued + self.zero_paid <= self.source + self.income
        assert (self.k+1)*self.t <= self.income + self.loss
        assert self.built_meter <= 4*self.issued - 2*(self.issued-self.retired)
        if self.constant:
            assert self.loss == 0 and self.issued - self.retired == self.source

    def next(self, row):
        row = tuple(map(Q, row))
        if len(row) < len(self.row) or any(v < 0 for v in row):
            raise ValueError("nonnegative weights and append-only row identities required")
        if any(a < b for a, b in zip(self.row, row)):
            raise ValueError("weight increase")
        self.constant &= self.row == row[:len(self.row)]
        fresh = frozenset(range(len(self.row), len(row)))
        self.clock += 1
        self.cut.extend([self.clock] * len(fresh))
        self.birth.extend([len(self.rows)] * len(fresh))
        self.source += mass(fresh, row)
        self.rows.append(row)
        self.row = row
        if fresh:
            self.activate(fresh)
        while len(self.snapshot()) > self.k:
            assert len(self.snapshot()) == self.k+1 and self.pools
            e = min(p.trigger for p in self.pools)
            assert self.t < e
            self.t = e
            self.stats["ticks"] += 1
            self.activate()
        self.stats["frozen"] += self.t == self.ends[-1]
        self.ends.append(self.t)
        self.check_state()
        current = frozenset(self.snapshot())
        self.build += sum(mass(f, row) for f in current - self.prev)
        assert self.build <= self.built_meter
        self.prev = current
        self._check_prices()
        return current

    def step(self, frame: Frame):
        """Run the decreasing-weight policy and freeze every new LSM image."""
        row = tuple(v if frame.latest & (1 << i) else 0
                    for i, v in enumerate(frame.sizes))
        blocks = self.next(row)
        new = {}
        for block in blocks:
            if block in self.mapping:
                new[block] = self.mapping[block]
            else:
                mask = sum(1 << x for x in block)
                new[block] = frame.project(mask)
                assert frame.weight(new[block]) == mass(block, row)
        self.mapping = new
        now = frozenset(new.values()) - {0}
        self.published += sum(frame.weight(g) for g in now - self.last)
        assert self.published <= self.build
        self.last = now
        return validate(now, frame.universe, self.k)

    def compare(self, h, bound):
        """Supply an offline bill only after the state has been published."""
        if not 1 <= h <= self.k:
            raise ValueError("require 1 <= h <= k")
        d = self.k + 1 - h
        assert self.source + self.income <= bound + h*self.t
        assert d*self.t <= bound - self.source + self.loss
        assert d*self.published <= 4*(self.k+1)*bound
        if self.constant:
            assert d*(self.published - 2*self.source) <= 4*(self.k+1)*(bound - self.source)
