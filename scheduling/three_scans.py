"""Whole-file scheduler using up to three dry scans. See three_scans.md.

A scan is speculative only in memory. Activation and physical writing are
committed exactly once. No future input or price decreases are queried.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as Q

from cushion import Cushion, Wallet, spare
from measured_relay import MeasuredRelay, MeasuredRelayLSM
from relay import RelayLSM
from served import File, pieces, split_paid, union
from served_dynamic import Contract

SIGMA = Q(7, 20)
ETA = 1 + SIGMA
SLOPE = Q(3, 5)
MARGIN = 1 - SIGMA * ETA
RMAX = MARGIN / SIGMA
TMAX = RMAX - ETA
UMAX = SLOPE * TMAX / (1 - SLOPE)


@dataclass(slots=True)
class Debt(Contract):
    reduction: Q = Q(0)


@dataclass(slots=True)
class Scan:
    free: list
    rem: list
    locked: list
    mode: str
    wake: Q
    park: object
    A: Q
    U: Q
    C: Q
    gap: Q


class ThreeScans(Cushion):
    def allocate(
        self,
        owner,
        rest,
        when,
        mode,
        chosen,
        pledged,
        credit,
        nominal,
        unpaid=Q(0),
        reduction=Q(0),
    ):
        a = Debt(
            owner,
            rest,
            when,
            mode,
            tuple(h.mask for h in chosen),
            tuple(h.mask for h in pledged),
            credit,
            self.now,
            nominal,
            unpaid,
            reduction,
        )
        a.reserve(self.now)
        self.pools.append(a)
        self.stats[mode] += 1

    def scan(self, e, rem, seed=Q(0), debt=Q(0), short=Q(0)):
        # Owner deadline e. For the alternative scan, the working deadline
        # e-short is earlier, but all pools ending by e are still absorbed.
        s = self.now
        assert e >= s + short and 0 <= debt
        assert debt <= ETA * seed or (not seed and debt < e - s)
        assert not short or (not seed and not debt)
        free = list(self.pools)
        rest = list(rem)
        locked = []
        last = None
        A = U = C = Q(0)
        parked = None
        while True:
            cap = e if short else e + seed + C
            later = []
            for pool in free:
                if pool.cap > cap:
                    later.append(pool)
                else:
                    rest.extend(pool.files)
            free = later
            rest = [replace(r, extra=Q(0)) if r.end == s and spare(r) else r for r in rest]
            rest.sort(key=lambda r: (r.end, r.mask))
            assert all((s if last is None else last) <= r.end <= cap for r in rest)
            g = e - short - A
            if not short:
                g += ETA * (seed + C) - debt
            h = min(free, key=lambda p: (p.wake, -p.cap, p.anchor.mask), default=None)
            if last is not None and g <= last:
                f, mode = last, "edge"
                break
            end = min(e - short, g)
            first = min(end, rest[0].end) if rest else end
            if h and (h.wake < first or (short and h.wake == first)):
                f, mode, parked = h.wake, "park", h
                break
            if not rest or rest[0].end > end:
                f, mode = end, ("gap" if locked or seed or short else "solo")
                break
            x = rest[0]
            if x.end + spare(x) > g:
                f, mode = x.end, "spare"
                break
            rest.pop(0)
            locked.append(x)
            last = x.end
            u = x.incomplete(s)
            A += x.reserve(s)
            U += u
            C += x.mass - u
        assert s <= f <= e - short and U <= A
        assert all(r.end <= f for r in locked) and all(r.end >= f for r in rest)
        assert not h or h.wake >= f
        gap = g - f if mode == "spare" else Q(0)
        assert gap >= 0
        return Scan(free, rest, locked, mode, f, parked, A, U, C, gap)

    def commit(self, plan):
        ids = {id(p) for p in plan.free}
        for p in self.pools:
            if id(p) not in ids:
                self.stats["swallowed_" + p.mode] += 1
        self.pools = plan.free

    def arrange(self, owner, rem):
        self.ordinary(owner, self.scan(owner.end, rem))

    def ordinary(self, owner, plan, seed=None, length=Q(0), debt=Q(0)):
        self.commit(plan)
        s, e = self.now, owner.end
        f, D = plan.wake, e - s
        assert owner.reserve(s) == D
        assert seed or not length
        rest = plan.rem
        if not seed and not plan.locked:
            self.unspent(f - s)
            if plan.park:
                plan.park.rest.extend([owner, *rest])
                self.stats["park"] += 1
            elif plan.mode == "solo":
                assert f == e and not rest
                self.allocate(owner, [], e, "solo", [owner], [owner], D, owner.mass)
            else:
                assert plan.mode == "spare" and f > s
                self.allocate(owner, rest, f, "defer", [owner], [owner], D + e - f, 0)
            return
        c = length
        units = []
        locked = []
        if seed is not None:
            assert seed.end == e + c
            assert all(e <= x.start and x.end <= e + c for x in seed.units)
            units.extend(seed.units)
            locked.append(seed)
        for x in plan.locked:
            done, waiting = split_paid(x.units, s)
            units.extend(waiting)
            fresh = self.issue(done, e + c, "early")
            units.extend(fresh)
            c += sum((x.mass for x in fresh), Q(0))
            locked.append(x)
        assert c == length + plan.C
        self.loss += SIGMA * c
        self.booked += c
        amount = D + plan.A + (2 + SIGMA) * c - plan.U - debt
        member = Wallet(self.materialize(union(locked)), tuple(units), e + c, ETA * c - debt)
        assert member.mass <= c + plan.U and member.reserve(s) <= amount
        self.stats["strict_excess"] += File.reserve(member, s) > e + c - s
        if plan.park:
            plan.park.rest.extend([member, owner, *rest])
            self.stats["park_early"] += 1
            return
        mode = "gap" if plan.mode == "solo" else plan.mode
        self.allocate(
            member, [owner, *rest], f, mode, [member], [member], amount, plan.U, c, debt
        )

    def bridge(self, owner, rest, p, t, trial):
        # Delay activation. Only the packed files' old clocks are kept.
        E, s = owner.end, self.now
        short = t + min(trial.C, t / ETA)
        plan = self.scan(E, rest, short=short)
        self.commit(plan)
        f, W = plan.wake, plan.U + plan.C
        assert f <= trial.wake < E - p
        assert plan.C <= trial.C and plan.C < t / ETA
        assert rest[0].mask not in {r.mask for r in plan.locked}
        assert 0 < t <= TMAX * p and t + plan.C <= short
        locked = plan.locked
        rest = plan.rem
        if locked:
            candidate = File(self.materialize(union(locked)), pieces(locked), E - short)
            assert candidate.mass == W and candidate.reserve(s) == E - short - s
            rest = [candidate, *rest]
            selected = [candidate]
            cash = E - s - t + plan.A - W
        else:
            self.unspent(f - s)
            selected = []
            cash = E - f - t
        if plan.park:
            plan.park.rest.extend([owner, *rest])
            self.stats["bridge_park"] += 1
            return
        assert plan.A + plan.gap >= E - f - short
        assert (MARGIN - SIGMA) * (E - f) >= MARGIN * (t + short / SIGMA)
        self.allocate(owner, rest, f, "bridge", selected, selected, cash, W, plan.gap)

    def recover(self, rest, q):
        if q:
            j = next(j for j, x in enumerate(rest) if x.end == self.now and spare(x) >= q)
            self.stats["spare_released"] += 1
            self.paid_spare += q
            rest[j] = replace(rest[j], extra=Q(0))

    def switch(self, pool):
        f = self.now
        owner = pool.anchor
        rest = list(pool.rest)
        E = owner.end
        L = E - f
        self.recover(rest, pool.unpaid)
        K = pool.balance(f) + pool.unpaid
        pack = None
        if pool.chosen:
            assert pool.chosen == (rest[0].mask,)
            pack = replace(rest.pop(0), end=f)
            assert pack.incomplete(f) == 0
        w = Q(0) if not pack else pack.mass
        d = pool.nominal - w
        assert d >= 0
        self.drop += d
        if K + SIGMA * d >= L:
            self.loss += max(0, L - K)
            if pack:
                rest.insert(0, pack)
            self.stats["kept"] += 1
            return owner, rest
        assert pack and w > 0
        main = File(pack.mask, self.issue(pack.units, E, "promote"), E + w)
        need = 2 * (L + w) - K - 3 * w
        if need <= SIGMA * (d + w):
            self.loss += max(0, need)
            self.booked += w
            self.stats["promoted"] += 1
            return main, [owner, *rest]
        self.stats["bridge_repeat"] += 1
        t, u = need - SIGMA * (d + w), L - K - SIGMA * d
        return self.critical(owner, rest, main, d, Q(0), w, t, u)

    def settle(self, pool):
        if pool.mode == "bridge":
            return self.switch(pool)
        f = self.now
        first = pool.anchor
        rest = list(pool.rest)
        if pool.mode == "defer":
            assert pool.balance(f) == 2 * (pool.cap - f)
            return first, rest
        done, future = split_paid(first.units, f)
        w = sum((x.mass for x in done), Q(0))
        if pool.mode == "solo":
            assert not future and not rest and pool.cap == f
            if not w:
                self.archive(first.mask, Q(0))
                return None, []
            return File(first.mask, self.issue(done, f, "renew"), f + w), []

        base = rest[0]
        e = base.end
        v, c, U = e - f, pool.unpaid, pool.nominal
        p = c + w
        d = U - w
        assert pool.cap == e + c and d >= 0 and v >= 0
        self.drop += d
        self.loss -= SIGMA * c
        z = pool.reduction
        K = pool.balance(f) - SIGMA * c
        A = K - v - 2 * c + U + z
        assert A >= U
        q = max(Q(0), v - A + ETA * c - z) if v else Q(0)
        if q:
            assert pool.mode == "spare"
            self.recover(rest, q)
        rho = A - U + q
        N = v - w - rho + z
        assert N == 2 * (v + p) - K - 3 * w - q
        assert (not v and N <= z) or N <= d - ETA * c + 2 * z
        early = self.issue(done, pool.cap, "settled")
        main = File(first.mask, tuple(future) + early, pool.cap + w)
        if N <= SIGMA * (d + p):
            need = max(Q(0), N)
            self.loss += need
            self.booked += w
            self.stats["normal_paid"] += int(need > 0)
            self.stats["discount_repaid"] += int(z > 0)
            if need or q or z:
                self.records.append(("normal", f, v, d, c, w, q, need, z))
            if not first.mass and not c:
                self.archive(first.mask, v)
                return base, rest[1:]
            return main, rest
        assert v > 0
        T = c - rho + z
        assert v + 3 * p == K + 3 * w + q + T
        t, u = N - SIGMA * (d + p), T - SIGMA * d
        if u <= 0:
            self.loss += max(Q(0), T)
            self.booked -= c
            self.stats["forward"] += 1
            self.stats["forward_paid"] += int(T > 0)
            self.records.append(("forward", f, v, d, c, w, q, T))
            self.ordinary(base, self.scan(e, rest[1:], p), main, p)
            return None, []
        if z:
            self.stats["restart_discount"] += 1
        return self.critical(base, rest[1:], main, d, c, w, t, u)

    def critical(self, base, rem, main, d, c, w, t, u):
        f, e, p = self.now, base.end, c + w
        v = e - f
        assert 0 < t <= TMAX * p and 0 < u <= UMAX * p and p > 0
        assert t - u == v - ETA * p and u <= SLOPE * (RMAX * p - v)
        assert main.end == e + p and v > p
        trial = self.scan(e, rem, p, u)
        v2 = e - trial.wake
        safe = (1 - SIGMA) * v2 + ETA * u <= SIGMA * (1 + ETA) * (p + trial.C)
        stays = ETA * u <= (SLOPE - SIGMA) * (RMAX * (p + trial.C) - v2)
        if trial.park or safe or stays:
            self.stats["discount"] += 1
            self.stats["invariant_only"] += int(not trial.park and not safe)
            self.loss += SIGMA * d
            self.booked -= c
            self.records.append(("discount", f, v, d, c, w, t, u, v2, trial.C))
            self.ordinary(base, trial, main, p, u)
            return None, []
        assert v2 > 0
        assert (MARGIN - SIGMA) * (p + v2) >= MARGIN * (
            (1 / SIGMA - 1 - ETA) * trial.C + (1 + 1 / SIGMA) * t
        )
        assert (MARGIN - SIGMA) * (p + v2) >= MARGIN * (t + (t + min(trial.C, t / ETA)) / SIGMA)
        self.loss += SIGMA * (d + p)
        self.booked += w
        rest = [base, *rem]
        middle = self.scan(e + p, rest, debt=t)
        assert middle.C <= trial.C and middle.wake <= trial.wake
        assert len(middle.locked) <= len(trial.locked)
        if ETA * middle.C >= t:
            self.stats["middle"] += 1
            self.records.append(("middle", f, v, d, c, w, t, u, v2, trial.C, middle.C))
            self.ordinary(main, middle, debt=t)
        else:
            self.stats["delay"] += 1
            self.records.append(("delay", f, v, d, c, w, t, u, v2, trial.C))
            self.bridge(main, rest, p, t, trial)
        return None, []

    def audit(self):
        super().audit()
        assert self.loss <= SIGMA * (self.drop + self.booked)
        assert self.cost <= (3 + SIGMA) * (self.B0 + self.S + self.G)


class ThreeScansLSM(RelayLSM):
    def __init__(self):
        self.virtual = ThreeScans()
        self.images = {}


class MeasuredThreeScans(MeasuredRelay):
    def __init__(self):
        self.policy = ThreeScans()
        self.quotes = 0


class MeasuredThreeScansLSM(MeasuredRelayLSM):
    def __init__(self):
        self.virtual = MeasuredThreeScans()
        self.images = {}


def run(rows):
    a = ThreeScans()
    return a, [a.next_row(row) for row in rows]
