"""Size bound and finite components of the General reduction.

The universal synthetic universe is enormous. This module exposes exact
parameters, type enumeration, coordinate membership and allocation separately.
File names in real instances are bit masks. Batch numbers start at one.
"""

from fractions import Fraction as Q
from dataclasses import dataclass
from itertools import product, combinations
from math import ceil, comb


@dataclass(frozen=True)
class Size:
    files: int
    types: int
    touches: int
    reports: int
    branching: int
    coordinates: int
    values: int
    records: int
    error: Q


def size(m, K, rho=None):
    """Exact but potentially huge integers. None denotes a deterministic strategy."""
    if not (m >= 1 and K >= 1 and (rho is None or 0 < Q(rho) <= 1)):
        raise ValueError("arguments")
    q = 2 * m - 1
    L = 1 << q
    D = q * (m * K) ** q * (1 << (m * L))
    H = q * m * K
    M = D + 1 + (H if rho is None else ceil(D * H / Q(rho)))
    C = M**q
    N = m * sum(comb(C, j) * (L - 1) ** j for j in range(min(C, H) + 1))
    return Size(q, D, H, m + D, M, C, L, N, m * (Q(q, K) + Q(rho or 0)))


def vectors(coords, values, support):
    """All vectors on a sparse product, for small parameter checks."""
    for n in range(min(support, coords) + 1):
        for index in combinations(range(coords), n):
            for v in product(range(1, values), repeat=n):
                a = [0] * coords
                for h, z in zip(index, v):
                    a[h] = z
                yield tuple(a)


def bits(s):
    while s:
        yield s & -s
        s &= s - 1


def submasks(top):
    s = top
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & top


def profiles(batches, files):
    return tuple(
        frozenset(sum(1 << j for j, file in enumerate(files) if file & i) for i in bits(batch))
        for batch in batches
    )


@dataclass(frozen=True)
class Type:
    # Pairs (arrival number, price index) in order of the generators.
    prices: tuple
    profile: tuple

    def parent(self):
        if not self.prices:
            raise ValueError("root")
        j = len(self.prices) - 1
        n = self.prices[-2][0] if j else 0
        old = tuple(frozenset(p % (1 << j) for p in col) for col in self.profile[:n])
        return Type(self.prices[:-1], old)

    def pattern(self, batch, value):
        """Evaluate all the cylinder memberships in this coordinate."""
        if batch < 1:
            raise ValueError("batch")
        if batch > len(self.profile):
            return 0
        options = self.profile[batch - 1]
        p = 0
        for j in range(len(self.prices)):
            mask = 2 ** (j + 1) - 1
            zero = any(a & mask == p for a in options)
            one = any(a & mask == p + (1 << j) for a in options)
            if not (zero or one):
                raise ValueError("empty branch")
            if not zero or (one and value >> j & 1):
                p |= 1 << j
        return p


ROOT = Type((), ())


def witnesses(batches, budgets, K, tab, q):
    """Enumerate types currently feasible and one real witness for each.

    A later decrease can make assignments using an older arrival number
    feasible, so the full old universe at each candidate number is considered.
    """
    offers = []
    universe = 0
    for i, (batch, budget) in enumerate(zip(batches, budgets, strict=True), 1):
        universe |= batch
        for file in submasks(universe):
            for j in range(1, K + 1):
                if K * tab[file] <= budget * j:
                    offers.append((i, j, file))
    found = {ROOT: ()}

    def visit(prices, files):
        if len(files) >= q:
            return
        low = prices[-1][0] if prices else 1
        for i, j, file in offers:
            if i < low:
                continue
            a = prices + ((i, j),)
            b = files + (file,)
            t = Type(a, profiles(batches[:i], b))
            found.setdefault(t, b)
            # Distinct witnesses for one type may have different refinements.
            visit(a, b)

    visit((), ())
    return found


class Allocation:
    """Small explicit pools. A random pool never sees the set of touched IDs."""

    def __init__(self, M, q, rng=None):
        self.M, self.q, self.rng = M, q, rng
        self.pools = {ROOT: list(range(M**q))}
        self.labels = [ROOT] * M**q
        self.used = set()
        self.fixed = {}
        self.collisions = 0

    def advance(self, t):
        if t in self.pools:
            raise ValueError("already registered")
        old = self.pools[t.parent()]
        n = self.M ** (self.q - len(t.prices))
        if self.rng is None:
            chosen = [x for x in old if x not in self.used][:n]
            if len(chosen) != n:
                raise ValueError("insufficient copies")
        else:
            chosen = self.rng.sample(old, n)
        picked = set(chosen)
        self.collisions += len(picked & self.used)
        self.pools[t.parent()] = [x for x in old if x not in picked]
        self.pools[t] = chosen
        for x in chosen:
            self.labels[x] = t
        return chosen

    def touch(self, x, real):
        if self.collisions:
            raise ValueError("collision: use the full-history fallback")
        if x not in self.used:
            self.used.add(x)
            self.fixed[x] = real[self.labels[x]]
        return self.fixed[x]


def compress(generators, prefixes, K, budgets):
    """Replace long lists at the same epoch with a paid prefix.

    generators contains (coordinate, number in coordinate, epoch, bucket).
    The result lists all prefix offers explicitly.
    """
    counts = {}
    out = set(prefixes)
    for g in generators:
        i = g[2]
        counts[i] = counts.get(i, 0) + 1
        if counts[i] > K or budgets[i - 1] == 0:
            out.add(i)
    return [g for g in generators if g[2] not in out], out
