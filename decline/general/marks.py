"""Screen pending tails and match some of their first issues to deleted schedules.

Only the tag prices affect the policy. The per-packet lists in this file are
for reproducing the proof, and can be discarded along with the audit log.
"""

from collections import Counter
from fractions import Fraction as Q
from copy import copy
from .carry import C, FUND, EPS, FLOOR, a, b, CarryIntervals
from .lazy import LazyMeasured
from .prefix import Part, size, split

RATE = Q("4.635")
KAPPA = Q("2.0331")
TAG = Q("1.5568")
M = RATE / FUND
L = RATE + FUND + M
A = L / RATE
assert 0 < a < 1 and M > 1 and 1 - a <= a * b
assert (1 / b - a) * M <= C <= FUND / (FUND + 1)
assert 1 < TAG < KAPPA


def fraction(eps):
    theta = TAG / (KAPPA * (1 + eps))
    assert 0 < theta <= min(1, KAPPA - 1)
    return theta


def coefficients(eps):
    theta = fraction(eps)
    cost = (1 + A - theta) / (KAPPA - 1)
    assert cost * (TAG - 1) <= A - theta
    build = 1 + A + cost + A * (KAPPA * (1 + eps) + eps)
    return build, L + FLOOR * build


assert coefficients(EPS)[0] < Q("8.96938")
assert coefficients(EPS)[1] < Q("8.9694")


def beginning(units, limit):
    """Leftmost price mass, with a fixed arbitrary order inside each block."""
    for x in units:
        if not limit:
            return
        n = min(limit, x.size)
        yield Part(x.block, x.issued, x.start, x.start + n)
        limit -= n


class MarkIntervals(CarryIntervals):
    rate, extra, kappa, grant, factor = RATE, M - 1, KAPPA, L, A
    packet_factor = TAG

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
        self.theta = fraction(self.eps)
        self.marked = {}
        self.matched = Q(0)
        self.transfers = []

    def mark(self, target, young, removed, suffix, price):
        # Only the old packet of the retained pool passes on its slots.
        previous = self.marked.pop(target.packet, []) if target.packet else []
        for p in young:
            if p.packet:
                del self.marked[p.packet]
        local = [x for f in target.files for x in f.parts if x.block in removed]
        local.sort(key=lambda x: (x.block & -x.block, x.start))
        assert RATE * size(local) == sum(self.c[b] for b in self.local(target) & removed)
        limit = self.theta * price / RATE
        keep = list(beginning(local + previous, limit))
        assert size(keep) == min(limit, size(local) + size(previous))
        if target.packet:
            self.stats["passed"] += int(size(keep) > size(local))
            self.stats["packet_cut"] += int(not local)
        self.stats["empty_prefix"] += int(not keep)
        self.stats["short_prefix"] += int(size(keep) < limit)
        self.marked[suffix] = keep

    def new(self, block):
        if block in self.marked:
            # Executed time includes the original slots even if they were
            # removed before their scheduled start. No slot is reused.
            keep = self.marked.pop(block)
            done, _ = split(keep, self.now)
            assert RATE * size(done) <= self.theta * self.c[block]
            self.matched += RATE * size(done)
            self.stats["matched_packet"] += bool(done)
            self.stats["matched_pieces"] += len(done)
            self.transfers.extend((x.block, x.issued, self.t, x.start, x.end) for x in done)
        return super().new(block)

    def snapshot(self, ordered):
        # Markers are indexed by their ORIGINAL blocks. A complete old
        # suffix only counts blocks whose representative belongs to it.
        seen = Counter()
        for b in ordered:
            if b in self.marked:
                for x in self.marked[b]:
                    assert not x.block & ~b
                    seen[x.block] += RATE * x.size
            else:
                seen[b] += self.c[b]
        return dict(seen)

    def finish_frame(self, batch):
        cover = super().finish_frame(batch)
        assert set(self.marked) == {p.packet for p in self.pools if p.packet}
        live = sum(self.c[z] for z in self.marked)
        assert RATE * self.H0 == self.B0 + self.P - self.dead - live
        idle = self.retired - self.remote - RATE * (self.loss + self.boundary_loss)
        saved = self.remote + self.dead - self.packet_write
        # Even the unreleased roots already have their prefix or slack.
        outstanding = sum((RATE * size(xs) for xs in self.marked.values()), Q(0))
        assert outstanding <= self.theta * live
        assert self.theta * (self.P - self.dead) <= idle + saved + self.matched + outstanding
        h = self.H1 + self.matched / RATE
        cb, _ = coefficients(self.eps)
        assert (
            self.cost_upper
            <= (1 + A) * self.B0
            + (1 + A - self.theta) * self.P
            - (A - self.theta) * self.dead
            + L * h
            <= (cb - A * (KAPPA * (1 + self.eps) + self.eps)) * self.B0 + L * h
        )
        return cover

    def with_transfers(self):
        """A comparison-only view, after the online decisions are irrevocable."""
        result = copy(self)
        result.H1 += self.matched / RATE
        result.receipts = self.receipts + self.transfers
        return result


class MarkMeasured(LazyMeasured, MarkIntervals):
    pass
