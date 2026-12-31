"""Continuous-batch quotes for the suffix contraction in STACK_TAGS.md."""
from fractions import Fraction as Q

from sim.model import KV, amount, union, validate
from .stack_tags import Tag


def screen(loads, quote, kappa, eps, budget):
    """Nonincreasing exact suffix loads, same ordering for current prices.

    Return a suffix index and its price. Only one binary search is needed.
    """
    start = 0
    while start < len(loads) and loads[start] > budget:
        last = start
        while last+1 < len(loads) and loads[start] <= (1+eps)*loads[last+1]:
            last += 1
        bound = loads[last]
        price = quote(last)
        if kappa*price < bound:
            lo, hi = start, last
            while lo < hi:
                m = (lo+hi)//2
                q = quote(m)
                if kappa*q < bound:
                    hi, price = m, q
                else:
                    lo = m+1
            return lo, price
        start = last+1
    return None


def suffix_sums(values):
    out, s = [], 0
    for v in reversed(values):
        s += v
        out.append(s)
    return out[::-1]


class IntervalTags:
    """Use batch indices (zero-based, half-open). No calls on empty frames."""

    def __init__(self, eps=Q(1, 64), kappa=2):
        self.eps, self.kappa = Q(amount(eps)), Q(amount(kappa))
        if not 0 <= self.eps <= 1 or self.kappa <= 1:
            raise ValueError("need 0 <= eps <= 1 and kappa > 1")
        self.m = self.n = self.queries = 0
        self.live = ()
        self.images, self.witness = {}, {}
        self.birth = self.budget = self.erased = Q(0)

    def advance(self, nonempty, quote):
        self.fresh = None
        self.budget = self.erased = Q(0)
        if not nonempty:
            return ()
        cache = {}
        def ask(a, b):
            if (a, b) not in cache:
                cache[a, b] = Q(amount(quote(a, b)))
                self.queries += 1
            return cache[a, b]

        m, i = self.m, self.m+1
        all_price = ask(0, i)
        self.birth += min(ask(m, i), all_price)
        self.budget = self.eps*self.birth/(i*(i+1))
        sums = suffix_sums([x.fee for x in self.live])
        assert not sums or sums[0] <= self.birth

        def first(j):
            return self.live[j].first.bit_length()-1

        hit = screen(sums, lambda j: ask(first(j), m), self.kappa, self.eps, self.budget)
        cut, a = len(self.live), m
        if hit:
            cut, price = hit
            a = first(cut)
            self.erased = sums[cut]
            assert self.erased > self.kappa*price
        ops = [KV.delete(x.bit, 0) for x in reversed(self.live[cut:])]
        self.n += len(ops)
        fee = ask(a, i)
        duty = (1 << i)-(1 << a)
        tag = Tag(1 << self.n, duty, min(fee, all_price))
        self.witness[tag.bit] = duty if fee <= all_price else (1 << i)-1
        self.fresh = tag
        self.live = self.live[:cut]+(tag,)
        assert sum(x.fee for x in self.live) <= self.birth
        self.n += 1
        self.m = i
        return tuple(ops)+(KV(tag.bit, tag.fee),)

    def project(self, frame, files):
        """Each bit of a returned mask is one original nonempty batch."""
        assert frame.universe == (1 << self.n)-1
        files = validate(files, frame.universe)
        self.images = {f: self.images[f] if f in self.images else
                       union(self.witness[x.bit] for x in self.live if f & x.bit)
                       for f in files}
        return validate(sorted(set(self.images.values())-{0}), (1 << self.m)-1)
