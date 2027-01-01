"""A deterministic scheduler with an additional reserve on unfinished mass.

See couple.md. A proposed service block may be retracted only under a takeover,
and strictly before executing any positive amount of that block.
"""

from dataclasses import dataclass
from fractions import Fraction as Q

from cushion import Cushion, Wallet, spare
from measured_relay import MeasuredRelay, MeasuredRelayLSM
from relay import RelayLSM
from served import File, Unit, pieces, split_paid, union

SIGMA = Q(27, 100)
BETA = Q(3, 20)
ETA = 1 + SIGMA
MU = SIGMA + BETA
KAPPA = 1 - BETA
LAMBDA = 1 + BETA
HEDGE = ETA - BETA
ALPHA = MU * KAPPA / LAMBDA
MARGIN = 1 - MU * HEDGE
GAMMA = ETA - MARGIN
RMAX = MARGIN / ALPHA
TMAX = RMAX - ETA
SLOPE = Q(3, 8)
UMAX = SLOPE * TMAX / (1 - SLOPE)


def support(r, s):
    gross = r.reserve(s)
    need = File.reserve(r, s) + BETA * r.incomplete(s)
    assert gross >= need
    return gross


def released(r, s, budget, end=None):
    deadline = r.end if end is None else end
    w = Wallet(r.mask, r.units, deadline, budget - (deadline - s))
    assert support(w, s) == budget
    return w


@dataclass(slots=True)
class Pool:
    anchor: File
    rest: list
    wake: Q
    due: Q
    mode: str
    park: bool
    origin: Q
    credit: Q
    cargo: Q = Q(0)
    c: Q = Q(0)
    z: Q = Q(0)
    gap: Q = Q(0)
    target: int = 0
    rewind: tuple = ()
    is_short: bool = False
    empty: bool = False
    seeded: bool = False
    owner_start: Q = Q(0)
    owner_mass: Q = Q(0)
    waiting_mass: Q = Q(0)
    partner: int = 0
    width: Q = Q(0)

    @property
    def files(self):
        return [self.anchor, *self.rest]

    @property
    def cap(self):
        return self.anchor.end

    def balance(self, s):
        return self.credit - (s - self.origin)

    def reserve(self, s):
        amount = self.balance(s)
        assert amount >= 0
        if self.empty:
            amount += self.anchor.reserve(s)
        if self.is_short and not self.empty:
            amount += self.anchor.reserve(s)
            outside = self.rest[1:]
        elif self.empty:
            outside = self.rest
        else:
            amount += self.rest[0].reserve(s)
            outside = self.rest[1:]
        return amount + sum((support(r, s) for r in outside), Q(0))


@dataclass(slots=True)
class Scan:
    free: list
    rem: list
    locked: list
    mode: str
    wake: Q
    A: Q
    U: Q
    C: Q
    gap: Q
    target: int


class Couple(Cushion):
    def rewind_plans(self, p, commit):
        # Keep the exact old completed segment of each still-live portion.
        e = p.rest[0].end
        back = []
        for x in p.anchor.units:
            if x.start < e:
                assert x.end <= e
                back.append(x)
            else:
                old, fresh = next(
                    (u, v)
                    for _, pairs in p.rewind
                    for u, v in pairs
                    if v.item == x.item and v.start == x.start and v.end >= x.end
                )
                assert old.mass == fresh.mass
                back.append(Unit(x.item, old.start, old.start + x.mass))
        if commit:
            self.loss -= SIGMA * p.c
            self.booked -= p.c
            self.H -= p.c
            self.stats["withdrawn"] += int(p.c > 0)
            self.stats["short_release"] += 1
            for idx, _ in p.rewind:
                born, _, slots = self.history[idx]
                assert all(x.start >= self.now for x in slots)
                self.history[idx] = (born, "withdrawn", ())
        return File(p.anchor.mask, tuple(back), p.anchor.end)

    def expose(self, p, commit=False):
        # No mutation on a speculative scan. The same projection is evaluated
        # once more at commit, now retiring any canceled service reservations.
        s = self.now
        K = p.balance(s)
        if p.empty:
            v = p.cap - s
            assert K >= BETA * v
            return [released(p.anchor, s, LAMBDA * v), *p.rest]
        if p.is_short:
            v = p.cap - s
            main = released(p.anchor, s, v + BETA * p.c)
            q = released(p.rest[0], s, K - BETA * p.c)
            return [main, q, *p.rest[1:]]
        owner = p.rest[0]
        v = owner.end - s
        main = released(owner, s, v + BETA * p.owner_start)
        amount = K - BETA * p.owner_start
        if amount >= v + p.c + BETA * (p.c + p.cargo):
            raw = released(p.anchor, s, amount)
        else:
            assert not p.seeded
            raw = self.rewind_plans(p, commit)
            raw = released(raw, s, amount - (3 + SIGMA) * p.c, end=p.wake)
        return [raw, main, *p.rest[1:]]

    def arm(self, owner, rest, plan, credit, **options):
        p = Pool(
            owner,
            rest,
            plan.wake,
            plan.wake,
            plan.mode,
            plan.mode == "park",
            self.now,
            credit,
            gap=plan.gap,
            target=plan.target,
            **options,
        )
        if p.mode == "hold":
            p.waiting_mass = next(x.mass for x in rest if x.mask == p.target)
        self.expose(p)
        if p.empty:
            self.limit = p.due
        self.pools.append(p)
        self.stats[plan.mode] += 1
        self.stats["bridge"] += int(p.is_short)

    def advance(self, t):
        before = self.accounting()
        self.free += (t - self.now) * sum(p.empty for p in self.pools)
        super().advance(t)
        assert self.accounting() <= before

    def scan(self, e, rem, seed=Q(0), debt=Q(0), short=None, pair=Q(0)):
        s = self.now
        D = e - s
        assert D >= 0 and (short is None or (seed == debt == 0 and short < KAPPA * D))
        rest = list(rem)
        free = list(self.pools)
        locked = []
        last = None
        A = U = C = gap = Q(0)
        target = 0
        while True:
            cap = e if short is not None else e + seed + C
            later = []
            for pool in free:
                if pool.cap <= cap:
                    rest.extend(self.expose(pool))
                else:
                    later.append(pool)
            free = later
            for j, r in enumerate(rest):
                if r.end == s and spare(r):
                    assert not r.incomplete(s)
                    rest[j] = Wallet(r.mask, r.units, r.end, Q(0))
            rest.sort(key=lambda r: (r.end, r.mask))
            assert all(s <= r.end <= cap for r in rest)
            h = min((p.wake for p in free), default=None)
            g = (
                e - (U + short) / KAPPA
                if short is not None
                else e - (U - HEDGE * (seed + C) + debt) / KAPPA
            )
            if last is not None and g <= last:
                f, mode = last, "edge"
                break
            end = min(e, g)
            first = min(end, rest[0].end) if rest else end
            if h is not None and (h < first or (short is not None and h == first)):
                f, mode = h, "park"
                break
            if not rest or rest[0].end > end:
                f, mode = (
                    end,
                    (
                        "solo"
                        if not rest and not locked and not seed and short is None
                        else "gap"
                    ),
                )
                break
            x = rest[0]
            u = x.incomplete(s)
            a = support(x, s) - BETA * u
            fresh = x.mass - u
            assert last is None or x.end >= last
            c = seed + C + fresh
            if short is not None:
                can = U + u <= KAPPA * D - short
                tag = "short_hold"
            else:
                shape = U + u <= KAPPA * D + HEDGE * c - debt
                liquid = A + a - U - u + HEDGE * c - debt >= BETA * D
                if pair:
                    can = shape and (x.end == s or HEDGE * c - debt >= BETA * pair)
                    assert can or not shape
                else:
                    can = shape and (
                        liquid or (not seed and not debt and U + u + c <= KAPPA * D)
                    )
                tag = "hold" if shape else "profile"
            if not can:
                f, mode = x.end, tag
                gap = spare(x)
                target = x.mask
                break
            rest.pop(0)
            locked.append(x)
            last = max(last or s, x.end)
            A += a
            U += u
            C += fresh
        assert s <= f <= e and U <= A
        assert all(r.end <= f for r in locked) and all(r.end >= f for r in rest)
        assert h is None or h >= f
        if mode != "park":
            v = e - f
            if short is not None:
                assert U + gap >= KAPPA * v - short
            elif mode == "hold":
                assert not seed and not debt and target
                assert C + fresh < BETA * D / HEDGE and U + u > (KAPPA - BETA / HEDGE) * D
            elif v:
                assert U + gap >= KAPPA * v + HEDGE * (seed + C) - debt
        return Scan(free, rest, locked, mode, f, A, U, C, gap, target)

    def commit(self, plan):
        ids = {id(p) for p in plan.free}
        for p in self.pools:
            if id(p) not in ids:
                self.expose(p, True)
                self.stats["swallowed_" + p.mode] += 1
                self.stats["swallowed_bridge"] += int(p.is_short)
        self.pools = plan.free

    def recover(self, rest, plan):
        if plan.target:
            j = next(j for j, r in enumerate(rest) if r.mask == plan.target)
            x = rest[j]
            assert x.end == self.now and spare(x) == plan.gap
            self.paid_spare += plan.gap
            self.stats["spare_released"] += int(plan.gap > 0)
            rest[j] = Wallet(x.mask, x.units, x.end, Q(0))

    def arrange(self, owner, rem):
        self.ordinary(owner, self.scan(owner.end, rem))

    def ordinary(self, owner, plan, seed=None, length=Q(0), debt=Q(0), partner=0, width=Q(0)):
        self.commit(plan)
        s = self.now
        e = owner.end
        D = e - s
        assert owner.reserve(s) == D and not spare(owner)
        if seed is None and not plan.locked:
            if plan.mode != "park":
                if plan.mode == "solo":
                    assert not plan.rem and plan.wake == e
                else:
                    assert plan.target and plan.wake > s
                    plan.mode = "defer"
            self.arm(owner, plan.rem, plan, D, empty=True)
            return
        if plan.mode == "solo":
            plan.mode = "gap"
        locked = []
        units = []
        rewind = []
        c = length
        if seed is not None:
            assert seed.end == e + c and HEDGE * c - debt >= BETA * D
            assert all(e <= x.start and x.end <= e + c for x in seed.units)
            locked.append(seed)
            units.extend(seed.units)
        else:
            assert c == 0 and (debt == 0 or (partner and width > 0))
        for r in plan.locked:
            done, pending = split_paid(r.units, s)
            index = len(self.history)
            added = self.issue(done, e + c, "early")
            if added:
                rewind.append((index, tuple(zip(done, added, strict=True))))
            locked.append(r)
            units.extend(pending)
            units.extend(added)
            c += sum((x.mass for x in added), Q(0))
        assert c == length + plan.C and locked
        self.booked += c
        self.loss += SIGMA * c
        actual = File(self.materialize(union(locked)), tuple(units), e + c)
        U = plan.U
        amount = D + plan.A + (2 + SIGMA) * c - KAPPA * U - debt
        assert actual.mass <= U + c and U <= KAPPA * D + HEDGE * c - debt
        old = owner.incomplete(s)
        if amount - BETA * old < D + c + BETA * (c + U):
            self.stats["provisional"] += 1
            assert seed is None and not debt and U + c <= KAPPA * D
            guard = e - BETA * old + plan.A - U - c
            if guard < plan.wake:
                assert all(r.end <= guard for r in locked)
                plan.mode = "guard"
                plan.wake = guard
                plan.gap = Q(0)
                plan.target = 0
        self.stats["park_early"] += int(plan.mode == "park")
        self.arm(
            actual,
            [owner, *plan.rem],
            plan,
            amount,
            cargo=U,
            c=c,
            z=debt,
            rewind=tuple(rewind),
            partner=partner,
            width=width,
            seeded=seed is not None,
            owner_start=old,
            owner_mass=owner.mass,
        )

    def bridge(self, base, rem, main, p, t, trial):
        s = self.now
        E = main.end
        D = E - s
        owner = released(base, s, LAMBDA * (base.end - s))
        v = base.end - s
        reduction = min(BETA * v, LAMBDA * v - p)
        short = t + trial.C - reduction
        assert 0 <= reduction <= BETA * v
        plan = self.scan(E, [owner, *rem], short=short)
        self.commit(plan)
        f = plan.wake
        assert f <= trial.wake < base.end
        assert plan.C <= trial.C and E - f >= BETA * D + t + trial.C
        assert all(x.mask != owner.mask for x in plan.locked)
        rest = [owner, *(x for x in plan.rem if x.mask != owner.mask)]
        W = plan.U + plan.C
        credit = D - t + plan.A + BETA * plan.U - W
        if plan.locked:
            member = File(self.materialize(union(plan.locked)), pieces(plan.locked), f)
            rest.insert(0, member)
        self.arm(main, rest, plan, credit, cargo=W, c=p, is_short=True, empty=not plan.locked)

    def switch(self, plan):
        s = self.now
        main = plan.anchor
        rest = list(plan.rest)
        self.recover(rest, plan)
        packed = None if plan.empty else rest.pop(0)
        if packed:
            assert packed.end == s and not packed.incomplete(s)
        base = rest.pop(0)
        assert spare(base) >= BETA * (base.end - s)
        base = File(base.mask, base.units, base.end)
        p = plan.c
        v = base.end - s
        L = main.end - s
        assert L == v + p and v > 0
        alive = Q(0) if not packed else packed.mass
        if packed:
            rest.insert(0, Wallet(packed.mask, packed.units, s, Q(0)))
        d = plan.cargo - alive
        assert d >= 0
        self.drop += d
        F = L - plan.balance(s) - plan.gap
        if F <= SIGMA * d:
            self.loss += max(Q(0), F)
            self.stats["kept"] += 1
            return main, [released(base, s, LAMBDA * v), *rest]
        self.loss += SIGMA * (d - p)
        self.booked -= p
        z = ETA * p - LAMBDA * v + F - SIGMA * d
        self.stats["refund"] += 1
        self.records.append(("refund", s, v, p, d, alive, z))
        assert z <= SIGMA * (p + alive) and HEDGE * p - max(0, z) >= BETA * v
        z = max(Q(0), z)
        if z == 0:
            second = self.scan(base.end, rest, p, z)
            assert second.C >= alive
            self.ordinary(base, second, main, p, z)
            return None, []
        if (1 - ALPHA) * LAMBDA * v + (1 + MU) * z > GAMMA * (p + alive):
            assert d > 0
        self.stats["retried"] += 1
        return self.choose(base, rest, main, p, F - SIGMA * d, z, alive, retry=True)

    def settle(self, plan):
        assert not plan.park and self.now == plan.due
        if plan.is_short:
            return self.switch(plan)
        f = self.now
        first = plan.anchor
        rest = list(plan.rest)
        if plan.empty:
            assert plan.balance(f) == plan.cap - f
            if plan.mode == "defer":
                self.recover(rest, plan)
                return first, rest
            assert plan.mode == "solo" and not rest and f == plan.cap
            if not first.mass:
                self.archive(first.mask, Q(0))
                return None, []
            return File(first.mask, self.issue(first.units, f, "renew"), f + first.mass), []
        self.recover(rest, plan)
        base = rest.pop(0)
        e = base.end
        v = e - f
        done, future = split_paid(first.units, f)
        w = sum((x.mass for x in done), Q(0))
        d = plan.cargo - w
        assert v >= 0 and d >= 0
        if plan.mode == "hold":
            survivor = next(x.mass for x in rest if x.mask == plan.target)
            extra = plan.waiting_mass - survivor
            assert extra >= 0
            d += extra
            self.stats["hold_loss"] += int(extra > 0)
        z = plan.z
        c = plan.c
        p = c + w
        self.drop += d
        self.loss -= SIGMA * c
        available = plan.balance(f) - SIGMA * c + plan.gap + 3 * w
        T = v + 3 * p - available
        N = 2 * (v + p) + BETA * v - available
        assert N - T == LAMBDA * v - p
        fresh = self.issue(done, plan.cap, "settled")
        main = File(first.mask, tuple(future) + fresh, e + p)
        if plan.partner:
            old = next(x for x in rest if x.mask == plan.partner)
            rest.remove(old)
            first = File(old.mask, old.units, old.end)
            length = plan.width
            before = old.end - f
            assert before > 0 and base.end == old.end + length
            self.loss += SIGMA * (d - length)
            self.booked -= length + c
            weight = length + p
            charge = max(Q(0), ETA * length - LAMBDA * before + T - SIGMA * d)
            assert charge <= SIGMA * weight and HEDGE * weight - charge >= BETA * before
            assert (
                not charge
                or (1 - ALPHA) * LAMBDA * before + (1 + MU) * charge <= GAMMA * weight
            )
            group = File(base.mask | main.mask, tuple(base.units) + tuple(main.units), main.end)
            self.stats["paired"] += 1
            self.records.append(("paired", f, before, length, p, charge))
            self.ordinary(
                first, self.scan(old.end, rest, weight, charge), group, weight, charge
            )
            return None, []
        if plan.mode == "guard":
            assert z == 0 and not plan.seeded
            done_base, waiting_base = split_paid(base.units, f)
            amount = sum((x.mass for x in done_base), Q(0))
            lost = plan.owner_mass - base.mass
            self.drop += lost
            assert lost >= 0 and amount + lost >= plan.owner_start - v
            assert 0 < v <= BETA * (1 + 1 / HEDGE) * plan.owner_start
            independent = v + LAMBDA * p
            need = independent + 2 * (v + p + amount) - available - v - 3 * amount
            if need > SIGMA * (p + d + amount + lost):
                reduction = min(Q(0), HEDGE * p - BETA * v)
                assert T - reduction <= SIGMA * (d + lost)
                self.loss += max(Q(0), T - reduction)
                self.booked -= c
                self.stats["guard_forward"] += 1
                self.records.append(
                    ("guard_forward", f, v, c, w, d, lost, amount, T, reduction)
                )
                self.ordinary(base, self.scan(e, rest, p, reduction), main, p, reduction)
                return None, []
            more = self.issue(done_base, e + p, "protected")
            owner = File(base.mask, tuple(waiting_base) + more, e + p + amount)
            self.loss += max(Q(0), need)
            self.booked += w + amount
            self.stats["guard_paid"] += int(need > 0)
            self.records.append(("guard", f, v, c, w, d, lost, amount, need))
            return owner, [released(main, f, independent), *rest]
        if N <= SIGMA * (d + p):
            paid = max(Q(0), N)
            self.loss += paid
            self.booked += w
            self.stats["normal_paid"] += int(paid > 0)
            self.stats["discount_repaid"] += int(z > 0)
            if paid or z:
                self.records.append(("normal", f, v, c, w, d, z, paid))
            if not first.mass and not c:
                self.archive(first.mask, v)
                return base, rest
            return main, [released(base, f, LAMBDA * v), *rest]
        assert v > 0 and z <= SIGMA * c
        t = N - SIGMA * (d + p)
        u = T - SIGMA * d
        self.booked -= c
        if u <= 0:
            reduction = min(Q(0), HEDGE * p - BETA * v)
            assert u <= reduction
            due = max(Q(0), T - reduction)
            self.loss += due
            self.stats["forward"] += 1
            self.stats["below_zero"] += int(reduction < 0)
            self.records.append(("forward", f, v, c, w, d, T, reduction))
            self.ordinary(base, self.scan(e, rest, p, reduction), main, p, reduction)
            return None, []
        self.loss += SIGMA * d
        if plan.mode == "hold":
            self.stats["hold_debt"] += 1
        return self.choose(base, rest, main, p, t, u, survivor if plan.mode == "hold" else Q(0))

    def choose(self, base, rest, main, p, t, u, must, retry=False):
        f = self.now
        e = base.end
        v = e - f
        assert p > 0 and u <= SIGMA * (p + must) and HEDGE * p - u >= BETA * v
        assert t - u == LAMBDA * v - ETA * p and t > 0
        trial = self.scan(e, rest, p, u)
        assert trial.C >= must
        v2 = e - trial.wake
        strong = (1 - ALPHA) * LAMBDA * v2 + (1 + MU) * u <= GAMMA * (p + trial.C)
        weak = (1 + MU) * u <= (SLOPE - ALPHA) * (RMAX * (p + trial.C) - LAMBDA * v2)
        if trial.mode == "park" or strong or weak:
            self.stats["discount"] += 1
            self.stats["weak"] += int(trial.mode != "park" and weak and not strong)
            self.records.append(("discount", f, v, p, t, u, v2, trial.C, strong, weak))
            self.ordinary(base, trial, main, p, u)
        elif retry and u + SLOPE * LAMBDA * v > SLOPE * RMAX * p:
            assert LAMBDA * v2 > p and HEDGE * must - t >= BETA * p
            assert t < KAPPA * (v + p)
            old = released(base, f, LAMBDA * v)
            back = self.scan(main.end, [old, *rest], debt=t, pair=p)
            assert back.wake <= trial.wake < base.end
            assert must <= back.C <= trial.C and old in back.rem
            self.loss += SIGMA * p
            self.booked += p
            self.stats["pair"] += 1
            self.records.append(("pair", f, v, p, t, u, must, trial.C))
            self.ordinary(main, back, debt=t, partner=base.mask, width=p)
        else:
            assert u + SLOPE * LAMBDA * v <= SLOPE * RMAX * p
            assert 0 < t <= TMAX * p and 0 < u <= UMAX * p < SIGMA * p
            self.loss += SIGMA * p
            self.booked += p
            self.stats["delay"] += 1
            self.records.append(("delay", f, v, p, t, u, v2, trial.C))
            self.bridge(base, rest, main, p, t, trial)
        return None, []

    def audit(self):
        super().audit()
        assert 0 <= self.loss <= SIGMA * (self.drop + self.booked)
        assert self.cost <= (3 + SIGMA) * (self.B0 + self.S + self.G)


class CoupleLSM(RelayLSM):
    def __init__(self):
        self.virtual = Couple()
        self.images = {}


class MeasuredCouple(MeasuredRelay):
    def __init__(self):
        self.policy = Couple()
        self.quotes = 0


class MeasuredCoupleLSM(MeasuredRelayLSM):
    def __init__(self):
        self.virtual = MeasuredCouple()
        self.images = {}


def run(rows):
    a = Couple()
    return a, [a.next_row(row) for row in rows]
