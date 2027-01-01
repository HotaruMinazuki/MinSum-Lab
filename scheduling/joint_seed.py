"""Whole-file scheduler using a refundable transfer. See joint_seed.md.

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

SIGMA = Q(8, 25)
ETA = 1 + SIGMA
GAMMA = SIGMA * (1 + ETA)
MARGIN = 1 - SIGMA * ETA
RMAX = MARGIN / SIGMA
TMAX = RMAX - ETA
SLOPE = Q(3, 8)
UMAX = SLOPE * TMAX / (1 - SLOPE)


@dataclass(slots=True)
class Debt(Contract):
    reduction: Q = Q(0)
    partner: int = 0
    tail: Q = Q(0)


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


class JointSeed(Cushion):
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
        partner=0,
        tail=Q(0),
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
            partner,
            tail,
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

    def ordinary(self, owner, plan, seed=None, length=Q(0), debt=Q(0), partner=0, tail=Q(0)):
        self.commit(plan)
        s, e = self.now, owner.end
        f, D = plan.wake, e - s
        assert owner.reserve(s) == D
        assert seed or not length
        assert not partner or (not seed and tail > 0 and plan.locked and ETA * plan.C >= debt)
        if partner:
            assert any(z.mask == partner and z.end == e - tail for z in plan.rem)
            assert f < e - tail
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
            member,
            [owner, *rest],
            f,
            mode,
            [member],
            [member],
            amount,
            plan.U,
            c,
            debt,
            partner,
            tail,
        )

    def bridge(self, owner, rest, p, t, trial):
        # Delay activation. Only the packed files' old clocks are kept.
        E, s = owner.end, self.now
        short = t + trial.C
        base = rest[0]
        plan = self.scan(E, rest, short=short)
        self.commit(plan)
        f, W = plan.wake, plan.U + plan.C
        assert f <= trial.wake < E - p
        assert plan.C <= trial.C and short < E - s
        assert rest[0].mask not in {r.mask for r in plan.locked}
        assert 0 < t <= TMAX * p and t + plan.C <= short
        locked = plan.locked
        rest = [base, *(r for r in plan.rem if r.mask != base.mask)]
        assert len(rest) == len(plan.rem)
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
        assert E - f - p > short
        self.allocate(owner, rest, f, "bridge", selected, selected, cash, W, plan.gap, p)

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
        if pack:
            rest.insert(1, pack)
        F = L - K
        p = pool.reduction
        base = rest[0]
        v = base.end - f
        assert p > 0 and L == v + p
        if F <= SIGMA * d:
            self.loss += max(0, F)
            self.stats["kept"] += 1
            return owner, rest
        # Refund the provisional sigma*p. The package is physically present
        # but all its services have expired. Its deadline is now f.
        self.loss += SIGMA * (d - p)
        self.booked -= p
        t = F - SIGMA * d
        u = ETA * p - v + t
        assert t > 0 and t < v and u < ETA * p
        assert u <= SIGMA * (p + w)
        assert v + 3 * p - u == L + K + SIGMA * (d - p)
        self.records.append(("refund", f, v, d, p, w, t, u))
        self.stats["refunded"] += 1
        if u <= 0:
            self.stats["refunded_forward"] += 1
            self.ordinary(base, self.scan(base.end, rest[1:], p), owner, p)
            return None, []
        strong = (1 - SIGMA) * v + ETA * u <= GAMMA * (p + w)
        if not strong:
            assert d > 0
            self.stats["renewed_pair"] += 1
        if u > SLOPE * (RMAX * p - v):
            self.stats["restored_outside"] += 1

        return self.critical(base, rest[1:], owner, p, t, u, w)

    def coupled(self, pool, base, rest, main, d, c, w, T):
        # B is the component from before the bridge, M the discounted owner.
        # Their service slots ending at e and e+p have never moved.
        j = next(i for i, item in enumerate(rest) if item.mask == pool.partner)
        old = rest.pop(j)
        p, e = pool.tail, old.end
        v = e - self.now
        assert v > 0 and base.end == e + p and main.end == e + p + c + w
        amount = p + c + w
        self.loss += SIGMA * (d - p)
        self.booked -= p + c
        z = max(Q(0), ETA * p - v + T - SIGMA * d)
        # 'combined' is just a list of inputs to one physical materialization.
        combined = File(
            base.mask | main.mask, tuple(base.units) + tuple(main.units), e + amount
        )
        assert 0 <= z <= SIGMA * amount
        assert (1 - SIGMA) * v + ETA * z <= GAMMA * amount or not z
        self.records.append(("joint", self.now, v, p, c, w, z))
        self.stats["joint"] += 1
        self.stats["joint_paid"] += int(z > 0)
        self.ordinary(old, self.scan(e, rest, amount, z), combined, amount, z)
        return None, []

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
        if pool.partner:
            rest.pop(0)
            assert v > 0
            return self.coupled(pool, base, rest, main, d, c, w, c - rho + z)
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
        if z:
            self.stats["hard_after_weak"] += 1
        T = c - rho + z
        assert v + 3 * p == K + 3 * w + q + T
        t, u = N - SIGMA * (d + p), T - SIGMA * d
        self.booked -= c
        if u <= 0:
            self.loss += max(Q(0), T)
            self.stats["forward"] += 1
            self.stats["forward_paid"] += int(T > 0)
            self.records.append(("forward", f, v, d, c, w, q, T))
            self.ordinary(base, self.scan(e, rest[1:], p), main, p)
            return None, []
        self.loss += SIGMA * d
        assert u <= SLOPE * (RMAX * p - v)
        self.records.append(("pair", f, v, d, c, w, t, u))
        return self.critical(base, rest[1:], main, p, t, u)

    def critical(self, base, rem, main, p, t, u, guaranteed=Q(0)):
        f, e = self.now, base.end
        v = e - f
        assert t > 0 and 0 < u < ETA * p and p > 0
        assert t - u == v - ETA * p and main.end == e + p
        trial = self.scan(e, rem, p, u)
        v2 = e - trial.wake
        assert trial.C >= guaranteed and u <= SIGMA * (p + trial.C)
        safe = (1 - SIGMA) * v2 + ETA * u <= GAMMA * (p + trial.C)
        weak = ETA * u <= (SLOPE - SIGMA) * (RMAX * (p + trial.C) - v2)
        if trial.park or safe or weak:
            self.stats["weak"] += int(not trial.park and not safe)
            self.stats["discount"] += 1
            self.records.append(("discount", f, v, p, t, u, v2, trial.C))
            self.ordinary(base, trial, main, p, u)
            return None, []
        self.loss += SIGMA * p
        self.booked += p
        if u > SLOPE * (RMAX * p - v):
            z = t + max(0, p - v)
            assert z < main.end - f and ETA * guaranteed >= z and v2 > 0
            assert ETA * v2 >= (1 - SIGMA) * p + (MARGIN - SIGMA) * trial.C + ETA * z
            assert (2 * SIGMA + ETA * SIGMA) * v2 >= (ETA - GAMMA) * p + (
                ETA * MARGIN - GAMMA
            ) * trial.C + ETA * ETA * z
            plan = self.scan(main.end, [base, *rem], debt=z)
            assert plan.wake <= trial.wake and guaranteed <= plan.C <= trial.C
            assert all(r.mask == a.mask for r, a in zip(plan.locked, trial.locked))
            self.stats["couple"] += 1
            self.stats["extra_reduction"] += int(v < p)
            self.records.append(("couple", f, v, p, t, u, v2, trial.C, z))
            self.ordinary(main, plan, debt=z, partner=base.mask, tail=p)
            return None, []
        assert t <= TMAX * p and u <= UMAX * p
        assert v2 > t + trial.C
        self.stats["delay"] += 1
        self.records.append(("delay", f, v, p, t, u, v2, trial.C))
        self.bridge(main, [base, *rem], p, t, trial)
        return None, []

    def audit(self):
        super().audit()
        assert self.loss <= SIGMA * (self.drop + self.booked)
        assert self.cost <= (3 + SIGMA) * (self.B0 + self.S + self.G)


class JointSeedLSM(RelayLSM):
    def __init__(self):
        self.virtual = JointSeed()
        self.images = {}


class MeasuredJointSeed(MeasuredRelay):
    def __init__(self):
        self.policy = JointSeed()
        self.quotes = 0


class MeasuredJointSeedLSM(MeasuredRelayLSM):
    def __init__(self):
        self.virtual = MeasuredJointSeed()
        self.images = {}


def run(rows):
    a = JointSeed()
    return a, [a.next_row(row) for row in rows]
