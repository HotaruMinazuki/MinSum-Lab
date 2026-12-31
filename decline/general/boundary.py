"""General Min-Sum with a boundary-file credit. See BOUNDARY.md."""
from fractions import Fraction as Q

from sim.model import amount, union
from .interval_tags import screen, suffix_sums
from .prefix import Prefix

RATE = Q(107, 20)
FUND, EXTRA = Q(1543, 500), Q(543, 500)
KAPPA, FLOOR, EPS = Q(121, 50), Q(1, 8192), Q(1, 1024)
L = 1+RATE+FUND+EXTRA
A = L/RATE
assert FUND >= 3 and (FUND-1)*(1+EXTRA) >= RATE-1


def coefficients(eps):
    build = 1+A*(1+KAPPA*(1+eps)+eps)+(A+2)/(KAPPA-1)
    return build, L+FLOOR*build


assert max(coefficients(EPS)) < Q(1053, 100)


class Boundary(Prefix):
    """Full tables. R1 and R3 suffice."""
    rate, extra, fund, kappa = RATE, EXTRA, FUND, KAPPA
    grant, factor, floor = L, A, FLOOR
    use_boundary = True


class Intervals(Boundary):
    """R1-R3. Covers use one bit per nonempty batch, oldest bit first.

    advance(nonempty, quote) uses half-open indices. No cost feedback.
    paid is an accounting upper bound on the cumulative writes.
    """

    def __init__(self, *, eps=EPS, jumps=True, audit=False):
        super().__init__(check=False, jumps=jumps)
        self.eps = Q(amount(eps))
        if not 0 <= self.eps <= 1:
            raise ValueError("eps must lie between zero and one")
        self.c, self.image = {}, {}
        self.queries = self.m = 0
        self.audit_cuts = audit
        self.budgets = []

    @property
    def cost(self):
        raise AttributeError("true prices of arbitrary physical outputs are not queried")

    @property
    def cost_upper(self):
        return self.paid+self.reads

    def write(self, blocks, limit):
        blocks = set(blocks)
        assert sum(self.c[b] for b in blocks) <= limit
        self.paid += limit
        return union(self.image[b] for b in blocks)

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
        holders = {}
        for pool in self.pools:
            for f in pool.files:
                for part in f.parts:
                    holders[part.block] = pool
        # Distinct active blocks have disjoint duties, but can have holes.
        ordered = sorted(holders, key=lambda b: b & -b)
        prices = suffix_sums([self.c[b] for b in ordered])
        assert not prices or prices[0] <= self.B0
        budget = self.eps*(self.B0+self.c[batch])/(i*(i+1))

        def first(j):
            x = ordered[j]
            return (x & -x).bit_length()-1

        hit = screen(prices, lambda j: ask(first(j), m), self.kappa, self.eps, budget)
        if hit:
            cut, price = hit
            suffix = (1 << m)-(1 << first(cut))
            retire = prices[cut]
            assert retire > self.kappa*price
            removed = set(ordered[cut:])
            dest = max((holders[b] for b in ordered[cut:]), key=lambda p: p.cap)
            assert not dest.packet & ~suffix
            self.stats["replace"] += bool(dest.packet)
            self.stats["packets"] += 1
            self.stats["several_sources"] += len({holders[b] for b in removed}) > 1
            self.retired += retire
            self.expired += retire/self.rate
            self.P += price
            for pool in self.pools:
                for f in pool.files:
                    f.parts = [z for z in f.parts if z.block not in removed]
            dest.packet |= union(removed)
            dest.image = suffix
            self.c[dest.packet] = price
            self.image[dest.packet] = suffix
            self.paid += price
            ordered = ordered[:cut]
        if self.audit_cuts:
            self.snapshots.append({x: self.c[x] for x in ordered})
            self.budgets.append(budget)
        self.m = i
        return tuple(sorted(self.finish_frame(batch)))
