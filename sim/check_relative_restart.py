"""Exact checks for relative restart, including a heavy first record."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import comb
from random import Random

from .check_separated import constants


def root(x, p):
    # Smallest integer y for which y**p >= x, without taking floating logs.
    lo, hi = 0, 1 << ((x.bit_length() + p - 1) // p)
    while hi - lo > 1:
        y = (lo + hi) // 2
        if y**p >= x:
            hi = y
        else:
            lo = y
    assert (hi - 1) ** p < x <= hi**p
    return hi


@lru_cache(None)
def params(j, L):
    p = j - 2
    V0 = comb(j - 1 + 32 * j * j, j - 1)
    assert V0 <= (1 + 32 * j * j) ** (j - 1)
    T0 = 4 * V0
    T = (1 + 2 * j) * T0
    H = 16 * j * j * T
    C = H + T
    U = root((8 * j * C) ** p * C * L, p)
    B = U + T
    # P <= C*a*, m <= CL and R(p,m) <= ceil(p*(m+1)**(1/p)).
    r = root(p**p * (C * L + 1), p)
    assert comb(p + r, p) - 1 >= C * L
    assert 2 * C * r <= U
    assert H >= 4 * j * j * T and (T0 - V0) * 32 * j * j >= 4 * j * j * T0
    return B


def handoff(g, L, k, count):
    D = 0
    for j in range(g + 1, k + 1):
        p = j - 2
        X = root((100 * j**5 * (1 + D)) ** p, p - 1)
        B = params(j, L)
        for m in (1, X - 1, X, X + 1, X**2):
            # Compare the bound on J*D with max(X,m)/j^2. Here m=1+N.
            assert (100 * j**5 * D) ** p * m <= max(X, m) ** p
            count["restart inequalities"] += 1
        D = (B + 1) * L + X + 1
    return D


def layer(w, j, L, d, count):
    # Exact rational replay of the non-base layer. The q used for growth here
    # is 1/j^2, not the difference between two d values.
    c = d[j - 1]
    beta = d[j] / c - 1
    q = Q(1, j * j)
    B = params(j, L)
    W = [0, *accumulate(w)]
    n = len(w)
    assert w[0] >= 1 and all(0 <= u <= L for u in w[1:])

    @lru_cache(None)
    def E(a, t, h):
        if a >= t or t - a <= h:
            return 0
        if h == 1:
            return sum(W[x] - W[a] for x in range(a, t))
        return min(E(a, l, h) + W[l] - W[a] + E(l + 1, t, h - 1) for l in range(a, t))

    z = [Q(0)] * n
    cuts = [Q(0)] * n
    high = 0
    growth = Q(0)
    paid = Q(0)
    for t in range(1, n):
        K = W[t]
        for a in range(t - 1, 0, -1):
            g = (
                E(a, t + 1, j - 1)
                - E(a + 1, t + 1, j - 1)
                - E(a, t, j - 1)
                + E(a + 1, t, j - 1)
            )
            y = sum(z[a : t + 1])
            assert g >= 0
            if y >= 1 or not g:
                continue
            alpha = min(g, K * (1 - y) / d[j])
            delta = c * alpha * (beta + y) / (K - c * alpha)
            z[t] += delta
            assert K * delta + c * g * (1 - y - delta) == d[j] * alpha
            for s in range(a, t + 1):
                cuts[s] += alpha
            paid += alpha
            count["pairs"] += 1
        gamma = q if K >= B * w[t] else Q(1)
        if w[t]:
            count["low" if gamma == q else "high"] += 1
        if gamma == 1:
            high += w[t]
        extra = min(1 - z[t], gamma * w[t] / K)
        z[t] += extra
        growth += K * extra
        assert 0 <= z[t] <= 1 and high <= (B + 1) * L
        assert growth <= q * (W[t + 1] - W[1]) + (B + 1) * L
        assert paid <= E(0, t + 1, j)
        for s in range(1, t + 1):
            assert cuts[s] <= W[s]
            count["cut prefixes"] += 1
    count["histories"] += 1


def main():
    if not __debug__:
        raise RuntimeError("requires assertions")
    count = Counter()
    for g in (3, 5, 8, 12):
        for L in (1, 2, 123, 10**12):
            assert handoff(g, L, 15, count) > L
    rng = Random(20270101)
    d = constants(10)
    for j in range(4, 11):
        for L in (1, 7, 31):
            B = params(j, L)
            for first in (1, B - 1, B, 2 * B, B * L, B * L + 1):
                for rep in range(2):
                    w = [first] + [rng.randrange(L + 1) for _ in range(j + 6)]
                    w[1], w[2], w[-1] = 1, L, 0
                    layer(w, j, L, d, count)
    print(dict(count))


if __name__ == "__main__":
    main()
