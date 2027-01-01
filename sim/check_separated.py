"""Small rational audit for SEPARATED_SPREAD.md. No external dependencies."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
from math import ceil
from random import Random


def constants(k):
    d = [None, Q(1)]
    for _ in range(2, k + 1):
        c = d[-1]
        term = total = Q(1)
        for i in range(1, 49):
            term *= c / i
            total += term
        q = Q(ceil(10**10 * c / (total - 1)), 10**10)
        assert 0 < q < 1
        d.append(c + q)
    return d


def audit(w, k, d, count):
    prefixes = [Q(0), *accumulate(map(Q, w))]
    n = len(w)

    @lru_cache(None)
    def opt(a, t, j):
        # Extra writes only, through step t exclusive. Last whole merge at s.
        if a >= t:
            return Q(0)
        if not j:
            return None
        return min(
            opt(a, s, j) + prefixes[s] - prefixes[a] + opt(s + 1, t, j - 1)
            for s in range(a, t)
            if opt(s + 1, t, j - 1) is not None
        )

    @lru_cache(None)
    def online(b, t, j):
        if b >= t:
            return Q(0)
        if j == 1:
            return opt(b, t, 1)
        if not w[b]:
            return online(b + 1, t, j)
        c = d[j - 1]
        q = d[j] - c
        beta = q / c
        p = [Q(0)] * (t + 1)
        alpha = [Q(0)] * t
        reset = prefixes[b + 1]
        W = prefixes[t] - prefixes[b]
        rho = q / d[j]
        for i in range(b + 1, t):
            K = prefixes[i] - prefixes[b]
            if q * w[i] >= K:
                reset = prefixes[i + 1]
                count["jumps"] += 1
            else:
                assert prefixes[i + 1] - reset <= rho / (1 + rho) * (reset - prefixes[b])
            z = Q(0)
            for a in range(i - 1, b, -1):
                G = (
                    opt(a, i + 1, j - 1)
                    - opt(a, i, j - 1)
                    - opt(a + 1, i + 1, j - 1)
                    + opt(a + 1, i, j - 1)
                )
                assert G >= 0
                y = p[i] - p[a] + z
                if y >= 1 or G == 0:
                    continue
                x = min(G, K * (1 - y) / d[j])
                delta = c * x * (beta + y) / (K - c * x)
                assert K * delta + c * G * (1 - y - delta) == d[j] * x
                z += delta
                for s in range(a, i + 1):
                    alpha[s] += x
                count["pairs"] += 1
            den = K - (c - 1) * w[i]
            h = 1 - z if den <= 0 else min(1 - z, (q + (c - 1) * z) * w[i] / den)
            assert K * h + (c - 1) * w[i] * (1 - z - h) <= (d[j] - 1) * w[i]
            p[i + 1] = p[i] + z + h
            assert 0 <= z + h <= 1
        for s in range(b + 1, t):
            assert alpha[s] <= prefixes[s] - prefixes[b]
            count["cuts"] += 1
        edges = sorted({Q(0), Q(1), *(u % 1 for u in p)})
        value = Q(0)
        for lo, hi in zip(edges, edges[1:]):
            shift = (lo + hi) / 2
            start = b + 1
            price = Q(0)
            for i in range(start, t):
                if (p[i] + shift) // 1 < (p[i + 1] + shift) // 1:
                    price += prefixes[i] - prefixes[b] + online(start, i, j - 1)
                    start = i + 1
            price += online(start, t, j - 1)
            value += price * (hi - lo)
            count["shifts"] += 1
        assert value + W <= d[j] * (opt(b, t, j) + W)
        return value

    online(0, n, k)
    count["traces"] += 1


def main():
    if not __debug__:
        raise RuntimeError("requires assertions")
    rng = Random(875201)
    d = constants(10)
    counts = Counter()
    for k in range(2, 11):
        ratio = ceil(2 + d[k] / (d[k] - d[k - 1]))
        for _ in range(24):
            levels = list(range(rng.randrange(k + 1, k + 5)))
            rng.shuffle(levels)
            w = []
            for b in levels:
                w.append(ratio**b)
                if rng.randrange(2):
                    w.append(0)
            w.append(0)
            audit(w, k, d, counts)
    print(dict(counts))


if __name__ == "__main__":
    main()
