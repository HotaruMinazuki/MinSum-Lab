"""Whole-file scheduler for nonincreasing costs, using extra reserved read credit."""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

from relay import RelayLSM
from served import File, pieces, split_paid, union
from served_dynamic import Decaying

from root3 import ROOT
from measured_relay import MeasuredRelay, MeasuredRelayLSM

SIGMA = (ROOT - 1) / 2
ETA = 1 + SIGMA
assert 0 < SIGMA < 1 and SIGMA * (ETA + SIGMA) == 1 - SIGMA


@dataclass(frozen=True, slots=True)
class Wallet(File):
    extra: Q

    def reserve(self, s):
        budget = self.end - s + self.extra
        # File.reserve checks the whole piecewise-linear profile until the deadline.
        assert File.reserve(self, s) <= budget
        assert self.extra >= 0
        return budget


def spare(f):
    return getattr(f, "extra", Q(0))


class Cushion(Decaying):
    def __init__(self):
        super().__init__()
        self.seed = None
        self.loss = self.booked = self.paid_spare = Q(0)

    def accounting(self):
        return (
            self.built
            + self.area
            + self.free
            + self.zero_credit
            + self.potential()
            - 3 * self.H
            - self.loss
        )

    def arrange(self, owner, rem):
        s, e = self.now, owner.end
        D = e - s
        assert owner.reserve(s) == D
        locked, fresh, pending = [], [], []
        A = U = c = Q(0)
        if self.seed is not None:
            mask, booked, c = self.seed
            self.seed = None
            locked.append(File(mask, (), s))
            fresh.extend(booked)
            assert sum((x.mass for x in booked), Q(0)) <= c
            assert all(e <= x.start and x.end <= e + c for x in booked)
        last = None
        stages = 0

        def build():
            assert locked and U <= A
            charge = SIGMA * c
            self.loss += charge
            self.booked += c
            amount = D + A + (2 + SIGMA) * c - U
            member = Wallet(
                self.materialize(union(locked)), tuple(pending + fresh), e + c, ETA * c
            )
            assert member.mass <= c + U
            assert member.reserve(s) <= amount
            self.stats["strict_excess"] += File.reserve(member, s) > e + c - s
            self.stats["multi_stage"] += stages > 1
            self.stats["physical_packs"] += len(locked) > 1
            self.stats["partial"] += 0 < U < U + c
            return member, amount

        while True:
            added = self.absorb(e + c)
            self.stats["tie_admitted"] += bool(
                added and last is not None and any(r.end == last for r in added)
            )
            self.stats["rescan"] += bool(added and last is not None)
            rem.extend(added)
            rem = [replace(r, extra=Q(0)) if r.end == s and spare(r) else r for r in rem]
            rem.sort(key=lambda r: (r.end, r.mask))
            assert all((s if last is None else last) <= r.end <= e + c for r in rem)
            g = e - A + ETA * c
            h = self.earliest()
            if last is not None and g <= last:
                f, mode = last, "edge"
                break
            if h is not None and h.wake < min(e, g, rem[0].end if rem else e):
                assert h.cap > e + c
                if locked:
                    member, _ = build()
                    h.rest.append(member)
                    self.stats["park_early"] += 1
                else:
                    self.unspent(h.wake - s)
                    self.stats["park"] += 1
                h.rest.extend([owner, *rem])
                return
            if not rem and not locked:
                self.unspent(D)
                self.allocate(owner, [], e, "solo", [owner], [owner], D, owner.mass)
                return
            if not rem or rem[0].end > min(e, g):
                f, mode = min(e, g), "gap"
                break
            nxt = rem[0]
            if nxt.end + spare(nxt) > g:
                f, mode = nxt.end, "spare"
                if not locked:
                    assert f > s
                    self.unspent(f - s)
                    self.allocate(owner, rem, f, "defer", [owner], [owner], D + e - f, 0)
                    return
                break
            last = nxt.end
            rem.pop(0)
            old, waiting = split_paid(pieces([nxt]), s)
            plan = self.issue(old, e + c, "early")
            c += sum((x.mass for x in plan), Q(0))
            A += nxt.reserve(s)
            U += nxt.incomplete(s)
            locked.append(nxt)
            fresh.extend(plan)
            pending.extend(waiting)
            stages += 1

        assert locked and s <= f <= e
        assert all(r.end <= f for r in locked) and all(r.end >= f for r in rem)
        assert h is None or h.wake >= f
        member, balance = build()
        self.allocate(member, [owner, *rem], f, mode, [member], [member], balance, U, c)

    def settle(self, p):
        f = self.now
        left = p.balance(f)
        first = p.anchor
        rest = list(p.rest)
        assert self.seed is None
        if p.mode == "defer":
            assert left == 2 * (p.cap - f) and any(r.end == f for r in rest)
            return first, rest
        done, future = split_paid(first.units, f)
        w = sum((x.mass for x in done), Q(0))
        if p.mode == "solo":
            assert not future and not rest and p.cap == f
            if not w:
                self.archive(first.mask, Q(0))
                return None, []
            return File(first.mask, self.issue(done, f, "renew"), f + w), []

        base = rest[0]
        e = base.end
        v = e - f
        c, U = p.unpaid, p.nominal
        d = U - w
        self.drop += d
        assert p.cap == e + c and d >= 0 and v >= 0
        # Return the temporary advance. An intercepted contract never gets here.
        self.loss -= SIGMA * c
        K = left - SIGMA * c
        A = K - v - 2 * c + U
        assert A >= U
        q = max(Q(0), v - A + ETA * c) if v else Q(0)
        if q:
            assert p.mode == "spare"
            j = next(j for j, r in enumerate(rest) if r.end == f and spare(r) >= q)
            assert j > 0
            self.stats["spare_released"] += 1
            self.paid_spare += q
            rest[j] = replace(rest[j], extra=Q(0))
        need = max(Q(0), 2 * (p.cap - f + w) - K - 3 * w - q)
        assert need <= max(0, d - ETA * c)
        if need > SIGMA * (d + c):
            assert v > 0 and c <= SIGMA * d
            self.loss += c
            self.booked -= c
            assert K + 3 * w + c >= v + 3 * (c + w)
            fresh = self.issue(done, p.cap, "forward")
            self.seed = (first.mask, tuple(future) + fresh, c + w)
            self.stats["forward"] += 1
            self.stats["forward_paid"] += c > 0
            self.stats["forward_live"] += first.mass > 0
            self.records.append(("forward", f, v, d, c, w, q, c))
            return base, rest[1:]

        self.loss += need
        assert K + 3 * w + q + need >= 2 * (p.cap - f + w)
        if need or q:
            self.records.append(("normal", f, v, d, c, w, q, need))
            self.stats["normal_paid"] += need > 0
        if not first.mass and not c:
            self.archive(first.mask, v)
            return base, rest[1:]
        fresh = self.issue(done, p.cap, "renew")
        return File(first.mask, tuple(future) + fresh, p.cap + w), rest

    def audit(self):
        assert self.seed is None and self.accounting() <= 0
        assert self.booked <= self.H - self.B0 <= self.S
        assert self.drop <= self.expired == self.B0 - sum(self.weights)
        assert 0 <= self.loss <= SIGMA * (self.drop + self.booked)
        assert self.J <= self.free and self.transition <= self.zero_credit
        assert self.writes <= self.built
        assert self.reads <= self.area + self.G + self.J + self.transition
        assert self.cost <= 3 * (self.B0 + self.S) + self.G + self.loss
        # At each opening time consider all subsets, using separability.
        paid = [Q(0)] * len(self.weights)
        for k in range(self.t, -1, -1):
            excess = Q(0)
            for i, y in enumerate(self.duals[k]):
                paid[i] += y
                excess += max(0, paid[i] - (self.rows[k][i] if self.born[i] < k else 0))
            assert excess <= self.t + 1 - k
            self.stats["columns"] += 1
        self.stats["prefixes"] += 1


class CushionLSM(RelayLSM):
    def __init__(self):
        self.virtual = Cushion()
        self.images = {}


class MeasuredCushion(MeasuredRelay):
    def __init__(self):
        self.policy = Cushion()
        self.quotes = 0


class MeasuredCushionLSM(MeasuredRelayLSM):
    def __init__(self):
        self.virtual = MeasuredCushion()
        self.images = {}


def run(rows):
    a = Cushion()
    return a, [a.next_row(row) for row in rows]
