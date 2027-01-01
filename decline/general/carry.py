"""Defer a bounded part of the boundary cost to the immediately following scan."""

from dataclasses import dataclass
from fractions import Fraction as Q
from decline.general.lazy import LazyIntervals, LazyMeasured
from decline.general.prefix import File, Pool, size, split
from decline.general.reserve import remaining_reserve

RATE, FUND = Q("4.99857"), Q("2.415")
M = RATE / FUND
KAPPA, FLOOR, EPS = Q("2.23574"), Q(1, 65536), Q(1, 65536)
L = RATE + FUND + M
A = L / RATE
a, b = FUND - 2, FUND - 1
C = Q("0.61")
assert 0 < a < 1 and M > 1 and b * (1 - a) <= 1
assert (1 / b - a) * M <= C <= FUND / (FUND + 1)
assert (1 - a) <= a * b


def coefficients(eps):
    build = (1 + A) * KAPPA / (KAPPA - 1) + A * (KAPPA * (1 + eps) + eps)
    return build, L + FLOOR * build


assert coefficients(EPS)[0] < Q("9.483514")
assert coefficients(EPS)[1] < Q("9.483516")


class ProfileFile(File):
    def check(self, now):
        assert self.end >= now and all(p.end <= self.end for p in self.parts)


@dataclass(slots=True, eq=False)
class LedgerPool(Pool):
    held: Q = Q(0)
    debt: Q = Q(0)


def reserve(f, now, extra=M - 1):
    return remaining_reserve(f, now, extra)


class CarryIntervals(LazyIntervals):
    rate, fund, extra = RATE, FUND, M - 1
    kappa, floor, grant, factor = KAPPA, FLOOR, L, A

    def calendar_balance(self):
        M = 1 + self.extra
        phi = Q(0)
        for p in self.pools:
            phi += p.potential(self.now)
            for f in p.files:
                z = reserve(f, self.now, self.extra)
                if f is p.root:
                    assert p.held >= z
                    z = p.held
                elif p.crossing and f is p.rest[0]:
                    z = max(z, M * p.crossing - (p.wake - p.start))
                phi += z
        return phi

    def check_bank(self):
        phi = self.calendar_balance()
        lost = self.loss + self.boundary_loss
        assert self.late + self.boundary <= self.H1
        assert self.built + self.area + phi <= self.grant * (self.H0 + self.H1) + self.rate * lost
        assert self.packet_write <= self.remote + self.dead
        assert self.paid == self.built + self.packet_write
        assert self.rate * lost + self.remote <= self.retired
        assert self.kappa * self.P <= self.retired + self.packet_factor * self.dead
        assert self.retired <= self.B0 + self.P - self.dead
        assert self.rate * self.H0 <= self.B0 + self.P - self.dead

    def physical(self, parts, end):
        limit = self.rate * size(parts)
        self.built += limit
        file = ProfileFile(self.write((x.block for x in parts), limit), end, parts)
        file.check(self.now)
        return file

    def jump_cycle(self, pool):
        if not pool.debt:
            super().jump_cycle(pool)

    def absorb_edge(self, gap, span, pending):
        # Also used by Prefix.jump_cycle. Disable the cycle shortcut if there
        # could be any debt; an ordinary debt-free crossing is unchanged.
        return gap > a * span + max(Q(0), (1 + self.extra) * pending - span)

    def arrange(self, base, rem, packets, debt=Q(0)):
        M = 1 + self.extra
        s, e = self.now, base.end
        D = e - s
        assert D > 0 and 0 <= debt <= a * D
        A0 = U = Q(0)
        fresh, waiting = [], []
        E = e
        locked = 0

        def clear(incoming):
            nonlocal E, locked
            changed = False
            while True:
                for block in incoming:
                    plan, E = self.issue([self.new(block)], E)
                    fresh.extend(plan)
                    locked += 1
                    self.stats["released"] += 1
                more, incoming = self.take(E)
                if not more:
                    assert not incoming
                    return changed
                changed = True
                rem.extend(more)
                if not incoming:
                    return changed

        def lock(count):
            nonlocal A0, U, E, locked
            for file in rem[:count]:
                done, unpaid = split(file.parts, s)
                A0 += file.end - s + reserve(file, s, self.extra)
                U += size(unpaid)
                plan, E = self.issue(done, E)
                waiting.extend(unpaid)
                fresh.extend(plan)
                locked += 1
            del rem[:count]

        clear(packets)
        rho = Q(0)
        while True:
            rem.sort(key=lambda file: file.end)
            T = M * U
            j = 0
            mode = "gap"
            for file in rem:
                if min(e, e + debt - T) <= file.end:
                    break
                edge = size(split(file.parts, s)[1])
                if T + M * edge >= e + debt - file.end:
                    mode = "cross"
                    break
                T += M * edge
                j += 1
            f = rem[j].end if mode == "cross" else min(e, e + debt - T)
            assert s <= f <= e and T <= e + debt - f
            outer = self.earliest()
            if outer and outer.wake < f:
                h = outer.wake
                lock(sum(g.end <= h for g in rem))
                assert M * U < e + debt - h
                if clear([]):
                    self.stats["rescan"] += 1
                    assert all(g.end >= h for g in rem)
                    continue
                f, mode = h, "sleep"
                assert outer.cap > E
            else:
                if mode == "cross":
                    gap = e + debt - f - T
                    assert 0 < gap <= M * edge
                    if b * (M * edge - gap) <= a * (f - s):
                        mode = "absorb"
                        rho = max(Q(0), reserve(rem[j], s, self.extra) - gap)
                        j += 1
                lock(j)
                clear([])
            break
        v, ell, c = e - f, f - s, E - e
        assert size(fresh) == c and size(waiting) == U
        assert debt <= C * c and A0 >= M * U + rho
        if mode == "absorb":
            short = M * U - v - debt
            assert 0 <= b * short <= a * ell
        else:
            assert M * U <= v + debt
        assert all(f <= file.end <= E for file in rem)
        assert all(x.end <= f for x in waiting)
        root = None
        crossing = held = Q(0)
        if locked:
            root = self.physical(waiting + fresh, E)
            held = (M - 1) * c + debt + rho
            assert reserve(root, s, self.extra) <= held
            bank = FUND * D - debt + A0 + self.grant * c - self.rate * (U + c) - held
            assert bank >= D + c + ell
            if mode == "cross":
                assert rem and rem[0].end == f
                crossing = size(split(rem[0].parts, s)[1])
            self.stats["held_extra"] += int(held > (M - 1) * c)
            self.stats["absorbed_extra"] += int(rho > 0)
        else:
            assert debt == 0
            bank = FUND * D
            assert mode == "sleep" or f > s
        self.stats[mode] += 1
        self.pools.append(
            LedgerPool(
                base, rem, f, mode, root, s, bank, U, crossing=crossing, held=held, debt=debt
            )
        )

    def settle(self, pool):
        M = 1 + self.extra
        f = self.now
        assert pool.wake == f and pool.mode != "sleep"
        self.pools.remove(pool)
        base, rem = pool.base, pool.rest
        packets = [pool.packet] if pool.packet else []
        funds = pool.balance(f) + pool.held
        previous_regular = self.H1 - self.late
        due = debt = Q(0)
        if pool.crossing:
            assert pool.root and rem and rem[0].end == f
            due = min(pool.crossing, size(rem[0].parts))
            self.boundary += due
            self.boundary_loss += pool.crossing - due
            funds += max(Q(0), M * pool.crossing - (f - pool.start))
        if pool.root:
            ready, pending = split(pool.root.parts, f)
            w = size(ready)
            d = pool.pending - w
            assert d >= 0 and all(x.start >= base.end for x in pending)
            self.loss += d
            gap = base.end - f + pool.debt - M * pool.pending
            missing = max(
                Q(0),
                (1 + FUND) * (pool.cap - f + w)
                + (M - 1) * (pool.cap - base.end + w)
                - funds
                - self.grant * w
                - self.rate * d,
            )
            assert missing <= C * pool.crossing
            assert missing <= a * (pool.cap - f + w)
            if missing:
                assert pool.mode == "cross" and missing <= a * gap
                self.stats["needed"] += 1
            debt = min(missing, C * due)
            assert missing - debt <= self.rate * (pool.crossing - due)
            self.stats["next"] += int(debt > 0)
            self.stats["chain"] += int(debt > 0 and pool.debt > 0)
            self.stats["paid_loss"] += int(debt < missing)
            plan, end = self.issue(ready, pool.cap, late=True)
            if end > base.end:
                rem = [base] + rem
                base = ProfileFile(pool.root.image, end, pending + plan)
            else:
                assert not pool.root.parts
        else:
            assert funds >= FUND * (base.end - f)
        if base.end == f:
            assert not debt
            files, extra = self.take(f)
            self.roll([base] + rem + files, packets + extra)
        else:
            self.arrange(base, rem, packets, debt)
        assert self.H1 - self.late >= previous_regular + due


class CarryMeasured(LazyMeasured, CarryIntervals):
    pass
