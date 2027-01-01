"""Partly undo a pending suffix cancellation at a marked block boundary.

The policy tests actual marker loads, not a multiple of each packet's
price. Every full block before an interior cut is restored in its old file.
No calendar event intervenes between a packet's creation and its removal.
"""

from copy import copy
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from sim.model import amount, union
from .carry import C, FUND, EPS, FLOOR, a, b, CarryIntervals
from .lazy import LazyMeasured
from .marks import beginning
from .prefix import File, size, split
from .interval_tags import suffix_sums

RATE = Q("4.4587")
KAPPA = Q("2.23")
TAG = KAPPA - 1
M = RATE / FUND
L = RATE + FUND + M
A = L / RATE
assert 0 < a < 1 and M > 1 and 1 - a <= a * b
assert (1 / b - a) * M <= C <= FUND / (FUND + 1)
assert 1 < TAG < A and 2 * TAG <= 1 + A


def coefficients(eps):
    per = (1 + A - TAG) / (KAPPA - 1)
    assert per * (TAG - 1) <= A - TAG
    cb = 1 + A + per + A * (KAPPA * (1 + eps) + eps)
    return cb, L + FLOOR * cb


assert max(coefficients(EPS)) < Q("8.72009")


@dataclass(slots=True, eq=False)
class Saved:
    file: File
    block: int
    parts: tuple
    price: Q
    witness: int
    rate: Q = RATE

    @property
    def load(self):
        return self.rate * size(self.parts)


def prefix(available, limit):
    kept = []
    for entry in available:
        if not limit:
            break
        if entry.load > limit:
            entry = replace(entry, parts=tuple(beginning(entry.parts, limit / entry.rate)))
        kept.append(entry)
        limit -= entry.load
    return kept


class RestoreIntervals(CarryIntervals):
    rate, extra, kappa, grant, factor = RATE, M - 1, KAPPA, L, A
    packet_factor = TAG
    mark_weight = Q(1)

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
        self.marked = {}
        self.matched = self.restored = Q(0)
        self.transfers = []

    def local_saved(self, pool, blocks):
        saved = []
        for file in pool.files:
            group = {}
            for x in file.parts:
                if x.block in blocks:
                    group.setdefault(x.block, []).append(x)
            for key, parts in group.items():
                saved.append(
                    Saved(file, key, tuple(parts), self.c[key], self.image[key], self.rate)
                )
                assert saved[-1].load == saved[-1].price
        return sorted(saved, key=lambda ent: ent.block & -ent.block)

    def mark(self, target, young, removed, suffix, price):
        # A partial truncation has already been performed. Store the
        # surviving original intervals, including their immutable sources.
        local = self.local_saved(target, removed)
        prev = self.marked.pop(target.packet, []) if target.packet else []
        for p in young:
            if p.packet:
                del self.marked[p.packet]
        TAG = self.packet_factor
        keep = prefix(local + prev, TAG * price)
        W = sum(entry.load for entry in keep)
        assert W <= TAG * price
        assert all(item.load == item.price for item in keep[:-1])
        assert all(any(f is item.file for f in target.files) for item in keep)
        self.marked[suffix] = keep
        self.stats["short_prefix"] += int(W < TAG * price)
        self.stats["passed"] += int(len(keep) > len(local))
        self.stats["over_price"] += int(W > price)

    def cancel(self, suffix, removed, price):
        for pool in self.pools:
            old = pool.packet
            if not old or not (old & suffix and old & ~suffix):
                continue
            # A block to the left of the cut cannot be the final
            # partially marked block. Reinstall its entire old calendar.
            saved = self.marked.pop(old)
            left = [e for e in saved if not e.block & suffix]
            right = saved[len(left) :]
            assert left and right and union(e.block for e in left) == old & ~suffix
            assert (right[0].block & -right[0].block) == (suffix & -suffix)
            for e in left:
                assert e.load == e.price and any(f is e.file for f in pool.files)
                e.file.parts.extend(e.parts)
                self.image[e.block] = e.witness
                self.c[e.block] = e.price
                self.retired -= e.price
                self.expired -= e.price / self.rate
                self.restored += e.price
                self.stats["restored_blocks"] += 1
                self.note_restoration(e)
            # An internal name for the residual immediately before it is
            # replaced. Its witness can still cover the whole old packet.
            tail = old & suffix
            self.c[tail] = self.c[old]
            self.image[tail] = self.image[old]
            self.marked[tail] = right
            pool.packet = tail
            removed = removed.difference({old}) | {tail}
            self.stats["interior_cut"] += 1
            break
        super().cancel(suffix, removed, price)

    def note_restoration(self, entry):
        """Hook for policies metering a restored prefix separately."""

    def new(self, block):
        if block in self.marked:
            marks = self.marked.pop(block)
            ready, _ = split([x for e in marks for x in e.parts], self.now)
            paid = list(beginning(ready, self.c[block] / self.rate))
            self.matched += self.rate * size(paid)
            self.stats["matched_packet"] += bool(paid)
            self.stats["matched_pieces"] += len(paid)
            self.stats["limited"] += int(size(ready) > size(paid))
            self.transfers.extend((x.block, x.issued, self.t, x.start, x.end) for x in paid)
        return super().new(block)

    def snapshot(self, ordered):
        seen = {}
        for block in ordered:
            if block in self.marked:
                for entry in self.marked[block]:
                    assert entry.block not in seen and not entry.block & ~block
                    seen[entry.block] = entry.load
            else:
                assert block not in seen
                seen[block] = self.c[block]
        return seen

    def advance(self, nonempty, quote):
        self.t = len(self.batches)
        assert self.now == self.t
        if not nonempty:
            if self.audit_cuts:
                self.snapshots.append({})
                self.budgets.append(Q(0))
            return tuple(sorted(self.finish_frame(0)))
        m, i = self.m, self.m + 1
        cache = {}

        def ask(left, right):
            if (left, right) not in cache:
                cache[left, right] = max(self.floor, Q(amount(quote(left, right))))
                self.queries += 1
            return cache[left, right]

        batch = 1 << m
        base, full = ask(m, i), ask(0, i)
        self.c[batch] = min(base, full)
        self.image[batch] = batch if base <= full else batch | self.universe
        budget = self.eps * (self.B0 + self.c[batch]) / (i * (i + 1))
        entries = self.snapshot(self.ordered())
        pos = 0
        count = 0
        while entries:
            ids = list(entries)
            vals = suffix_sums(list(entries.values()))
            assert vals[0] <= self.B0
            if pos >= len(ids) or vals[pos] <= budget:
                break
            end = pos
            while end + 1 < len(vals) and vals[pos] <= (1 + self.eps) * vals[end + 1]:
                end += 1
            first = (ids[end] & -ids[end]).bit_length() - 1
            q = ask(first, m)
            if vals[end] <= self.kappa * q:
                pos = end + 1
                continue
            suffix = (1 << m) - (1 << first)
            self.cancel(suffix, {x for x in self.ordered() if x & suffix}, q)
            count += 1
            new = self.snapshot(self.ordered())
            assert list(new) == ids[: len(new)]
            assert all(v <= entries[x] for x, v in new.items())
            assert (
                sum(list(new.values())[pos:])
                <= vals[pos] - vals[end] + self.mark_weight * self.packet_factor * q
            )
            entries = new
        self.stats["repeat"] += int(count > 1)
        if self.audit_cuts:
            self.snapshots.append(entries)
            self.budgets.append(budget)
        self.m = i
        return tuple(sorted(self.finish_frame(batch)))

    def finish_frame(self, batch):
        cover = super().finish_frame(batch)
        self.check_discounts()
        return cover

    def check_discounts(self):
        live = sum(self.c[z] for z in self.marked)
        assert set(self.marked) == {p.packet for p in self.pools if p.packet}
        assert RATE * self.H0 == self.B0 + self.P - self.dead - live
        idle = self.retired - self.remote - RATE * (self.loss + self.boundary_loss)
        saved = self.remote + self.dead - self.packet_write
        held = sum(e.load for group in self.marked.values() for e in group)
        assert held <= TAG * live
        assert TAG * (self.P - self.dead) <= idle + saved + A * self.matched + held
        h = self.H1 + self.matched / RATE
        cb, _ = coefficients(self.eps)
        assert (
            self.cost_upper
            <= (1 + A) * self.B0 + (1 + A - TAG) * self.P - (A - TAG) * self.dead + L * h
            <= (cb - A * (self.kappa * (1 + self.eps) + self.eps)) * self.B0 + L * h
        )

    def with_transfers(self):
        view = copy(self)
        view.H1 += self.matched / self.rate
        view.receipts = self.receipts + self.transfers
        return view


class RestoreMeasured(LazyMeasured, RestoreIntervals):
    pass
