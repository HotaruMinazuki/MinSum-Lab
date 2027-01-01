"""Finite reductions for Min-Sum. Masks are sets of records, not file IDs."""

from fractions import Fraction as Q
from math import ceil, comb


def union(masks):
    u = 0
    for x in masks:
        u |= x
    return u


class Lazy:
    """One union per transfer and no read-count increases on silent frames."""

    def __init__(self):
        self.images = {}
        self.files = frozenset()

    def step(self, arrivals, virtual):
        if arrivals or len(virtual) < len(self.files):
            block = union(virtual - self.images.keys())
            self.images = {s: self.images.get(s, block) for s in virtual}
            self.files = frozenset(self.images.values()) - {0}
        return self.files


class Stamps:
    """Insert present events and future announced times in arbitrary order."""

    def __init__(self, limit, delta):
        self.limit = limit
        self.width = 1 << (limit + 2)
        self.delta = Q(delta)
        self.seen = {Q(0): 0}

    def at(self, t):
        t = Q(t)
        if t in self.seen:
            return self.seen[t]
        if t < 0 or len(self.seen) > self.limit:
            raise ValueError("timestamp budget")
        first = (t // self.delta) * self.width
        left = max([first - 1] + [v for u, v in self.seen.items() if u < t])
        r = min([first + self.width] + [v for u, v in self.seen.items() if u > t])
        assert r - left > 1
        self.seen[t] = (left + r) // 2
        return self.seen[t]

    def sample(self, most_recent, t):
        return max(self.seen[most_recent], (Q(t) // self.delta) * self.width - 1)


def close(tab):
    """Minimum sum over partitions of a monotone upper table."""
    result = list(tab)
    for s in range(1, len(tab)):
        u = (s - 1) & s
        while u:
            result[s] = min(result[s], result[u] + result[s ^ u])
            u = (u - 1) & s
    return result


class RoundPrices:
    def __init__(self, levels):
        if not isinstance(levels, int) or levels <= 0:
            raise ValueError("grid")
        self.levels = levels
        self.births = Q(0)
        self.prior = [Q(0)]
        self.old = [Q(0)]

    def step(self, monotone):
        if len(self.old) < len(monotone):
            self.prior = self.old
            self.births += monotone[len(monotone) - len(self.old)]
        unit = self.births / self.levels
        upper = [ceil(v / unit) * unit if unit else Q(0) for v in monotone]
        for i, x in enumerate(self.prior):
            upper[i] = min(upper[i], x)
        self.old = close(upper)
        return self.old


def uniform_scripts(words, count):
    """Rounded scripts conditional on one entering cover.

    words maps a layout tuple to a list of (probability, jump-time tuple).
    The first layout starts immediately. Probabilities sum to one globally.
    """
    if not count:
        return []
    mass = {w: sum(p for p, _ in v) for w, v in words.items()}
    assert sum(mass.values()) == 1
    amounts = {w: int(mass[w] * count) for w in words}
    order = sorted(words, key=lambda w: mass[w] * count - amounts[w], reverse=True)
    for w in order[: count - sum(amounts.values())]:
        amounts[w] += 1
    out = []
    for w, k in amounts.items():
        if not k:
            continue
        dim = len(w) - 1
        samples = [[] for _ in range(k)]
        for j in range(dim):
            col = sorted((t[j], p) for p, t in words[w])
            i = 0
            s = col[0][1]
            for a in range(k):
                while 2 * k * s < (2 * a + 1) * mass[w]:
                    i += 1
                    s += col[i][1]
                samples[a].append(col[i][0])
        out.extend((w, tuple(t)) for t in samples)
    assert len(out) == count
    return out


def bounds(n, h, M):
    """Seed-rounding absolute error. Symbolic input size can be very large."""
    if min(n, h, M) < 1:
        raise ValueError("positive arguments required")
    L = sum(comb((1 << n) - 1, j) for j in range(n + 1))
    W = sum(L**j for j in range(1, n + 1))
    return Q(4 * n * n * h * h * L * W, M)


def reports(n, k):
    return n * (1 + k * ((1 << n) - 1))
