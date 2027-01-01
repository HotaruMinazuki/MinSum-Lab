"""General Min-Sum with late materialization inside the oldest affected pool."""
from fractions import Fraction as Q

from sim.model import amount, union
from decline.general.absorb import AbsorbIntervals
from decline.general.interval_tags import screen, suffix_sums
from decline.general.prefix import size

RATE, FUND = Q(49941, 10000), Q(26181, 10000)
M = RATE/FUND
KAPPA, FLOOR, EPS = Q(22347, 10000), Q(1, 65536), Q(1, 65536)
L = RATE + FUND + M
A = L/RATE
assert 2 < FUND < 3 and M > 1
assert (3-FUND)*M <= 1
assert (FUND-1)*(3-FUND) <= FUND-2


def coefficients(eps):
    build = (1+A)*KAPPA/(KAPPA-1) + A*(KAPPA*(1+eps)+eps)
    return build, L+FLOOR*build


assert coefficients(EPS)[0] < Q(951983, 100000)
assert coefficients(EPS)[1] < Q(951988, 100000)


class LazyIntervals(AbsorbIntervals):
    """R1-R3, disjoint intervals of batches as logical responsibility."""
    rate, fund, extra = RATE, FUND, M-1
    kappa, floor, grant, factor = KAPPA, FLOOR, L, A

    packet_factor = Q(0)

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(eps=eps, jumps=jumps, audit=audit)
        self.dead = self.remote = self.packet_write = Q(0)

    def check_bank(self):
        super().check_bank()
        assert self.packet_write <= self.remote+self.dead
        assert self.paid == self.built+self.packet_write
        assert self.rate*self.loss+self.remote <= self.retired
        assert self.retired <= self.B0+self.P-self.dead
        assert self.rate*self.H0 <= self.B0+self.P-self.dead

    @staticmethod
    def local(p):
        return {x.block for f in p.files for x in f.parts}

    def ordered(self):
        by_cap = sorted(self.pools, key=lambda p: -p.cap)
        assert len({p.cap for p in by_cap}) == len(by_cap)
        ordered = []
        seen = 0
        for p in by_cap:
            duties = sorted(self.local(p), key=lambda z: z & -z)
            ordered.extend(duties)
            if self.packet_factor and p.packet:
                ordered.append(p.packet)
            for z in duties + ([p.packet] if p.packet else []):
                assert not seen & z and z > 0
                seen |= z
                assert not (seen & (seen+1))
            if p.mode == "sleep":
                assert any(q.cap > p.cap and q.wake <= p.wake for q in by_cap)
        assert seen == self.universe
        return ordered

    def snapshot(self, ordered):
        return {x: self.c[x] for x in ordered}

    def mark(self, target, young, removed, suffix, price):
        """Optional accounting for service intervals deleted by this cut."""

    def cancel(self, suffix, removed, price):
        # Pending tails to the right of the cut, including the old local
        # packet. They all disappear, without counting as first issues.
        target = max((p for p in self.pools if self.local(p) & removed or p.packet in removed),
                     key=lambda p: p.cap)
        young = [p for p in self.pools if p.cap < target.cap]
        old_packets = [p.packet for p in [target]+young if p.packet]
        removed = removed.difference(old_packets)
        outside = [b for p in young for b in self.local(p)]
        assert set(outside) <= removed
        assert (union(old_packets) | union(removed)) == suffix
        retire = sum((self.c[b] for b in removed), Q(0))
        y = sum(self.c[b] for b in outside)
        z = sum(self.c[b] for b in old_packets)
        assert retire + self.packet_factor*z > self.kappa*price
        self.mark(target, young, removed, suffix, price)
        self.remote += y
        self.dead += z
        self.retired += retire
        self.expired += retire/self.rate
        self.P += price
        self.stats["packets"] += 1
        self.stats["replace"] += bool(target.packet)
        self.stats["retired_pools"] += len(young)
        self.stats["subsumed"] += len(old_packets)
        self.stats["cancel_sleep"] += sum(p.mode == "sleep" for p in young)
        self.stats["remote"] += bool(outside)
        self.pools = [p for p in self.pools if p.cap >= target.cap]
        for f in target.files:
            f.parts = [x for x in f.parts if x.block not in removed]
        # At most one extra physical file. Until release the ordinary
        # files of target still contain its own newly cancelled records.
        if not young:
            paid = Q(0)
            self.stats["deferred"] += 1
        elif price <= y+z:
            target.image = suffix
            paid = price
            self.stats["entire"] += 1
        else:
            target.image = union(self.image[b] for b in old_packets+outside)
            paid = y+z
            self.stats["partial_packet"] += 1
        target.packet = suffix
        self.c[suffix] = price
        self.image[suffix] = suffix  # witness for release, not target.image
        self.packet_write += paid
        self.paid += paid
        assert paid <= min(price, y+z)
        assert not suffix & ~(target.image | union(f.image for f in target.files))
        self.check_bank()

    def advance(self, nonempty, quote):
        self.t = len(self.batches)
        assert self.now == self.t
        if not nonempty:
            if self.audit_cuts:
                self.snapshots.append({})
                self.budgets.append(Q(0))
            return tuple(sorted(self.finish_frame(0)))
        m, i = self.m, self.m+1
        cache = {}

        def ask(a, b):
            if (a, b) not in cache:
                cache[a, b] = max(self.floor, Q(amount(quote(a, b))))
                self.queries += 1
            return cache[a, b]

        batch = 1 << m
        base, full = ask(m, i), ask(0, i)
        self.c[batch] = min(base, full)
        self.image[batch] = batch if base <= full else batch | self.universe
        ordered = self.ordered()
        pending = {p.packet for p in self.pools if p.packet}
        prices = suffix_sums([self.c[b]*(self.packet_factor if b in pending else 1)
                              for b in ordered])
        assert not prices or prices[0] <= self.B0
        budget = self.eps*(self.B0+self.c[batch])/(i*(i+1))

        def first(j):
            x = ordered[j]
            return (x & -x).bit_length()-1

        hit = screen(prices, lambda j: ask(first(j), m), self.kappa, self.eps, budget)
        if hit:
            cut, price = hit
            suffix = (1 << m)-(1 << first(cut))
            self.cancel(suffix, set(ordered[cut:]), price)
            ordered = ordered[:cut] + ([suffix] if self.packet_factor else [])
            assert ordered == self.ordered()
        if self.audit_cuts:
            self.snapshots.append(self.snapshot(ordered))
            self.budgets.append(budget)
        self.m = i
        return tuple(sorted(self.finish_frame(batch)))

    def logical_count(self):
        return sum(len(p.files)+bool(p.packet) for p in self.pools)

    def finish_frame(self, batch):
        self.batches.append(batch)
        self.universe |= batch
        if batch:
            self.B0 += self.c[batch]
            plan, e = self.issue([self.new(batch)], self.now)
            self.arrange(self.physical(plan, e), [], [])
        self.check_bank()
        logical = self.logical_count()
        start_area = self.area
        while self.pools:
            p = self.earliest()
            if p.wake > self.t+1:
                break
            if self.jumps:
                self.jump_cycle(p)
            self.tick(p.wake)
            self.settle(p)
            assert self.logical_count() <= logical
            logical = self.logical_count()
            self.stats['events'] += 1
            self.check_bank()
        self.tick(Q(self.t+1))
        self.ordered()
        cover = set()
        for p in self.pools:
            assert not p.packet & ~(p.image | union(f.image for f in p.files))
            cover.add(p.image)
            for f in p.files:
                f.check(self.now)
                cover.add(f.image)
                for b in {x.block for x in f.parts}:
                    assert not b & ~f.image
                    assert self.rate*size(x for x in f.parts if x.block == b) == self.c[b]
        cover.discard(0)
        assert union(cover) == self.universe
        assert len(cover) <= logical <= self.area-start_area
        self.reads += len(cover)
        assert self.reads <= self.area
        assert self.paid+self.reads <= (1+self.factor)*(self.B0+self.P)+self.grant*self.H1
        return cover


class LazyMeasured(LazyIntervals):
    """Integers within one unit of 2^17 times the current price."""
    def advance(self, nonempty, sample):
        def upper(a, b):
            z = sample(a, b)
            if type(z) is not int or z < -1:
                raise ValueError("expected an integer at least -1")
            return Q(max(2, z+1), 1 << 17)
        return super().advance(nonempty, upper)
