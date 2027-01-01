"""Exact minimax reserve audit. All fees integral, beta = p/q.

Each state gets its own finite-horizon minimax value. A future input may
adapt to the deterministic choices, as may an arbitrary legal reference.
A given static reference can instead be enforced by its priority order.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def subsets(items):
    for n in range(len(items) + 1):
        yield from map(frozenset, combinations(items, n))


def minimum_prefix(u, v):
    assert len(u) == len(v)
    s = t = 0
    for c, w in zip(sorted(u), sorted(v)):
        s += c - w
        t = max(t, s)
    return t


def audit(f, h, c, p, q, size, cap, stats, priority=None, expected=None):
    """Enumerate every legal action, including multi-file overflows."""
    assert p >= q > 0 and all(0 <= u <= v for u, v in zip(h, c))
    labels = tuple(range(len(c)))
    uniform = all(s == 1 for s in size)

    def fee(a):
        return sum(c[i] for i in a)

    feasible = {a for a in subsets(labels) if sum(size[i] for i in a) <= cap}
    states = [
        (s, m)
        for s, m in product(feasible, repeat=2)
        if not uniform or s == m or len(s) == len(m) == cap
    ]
    index = {state: j for j, state in enumerate(states)}

    def legal(s, ref):
        if s in feasible:
            return {s}
        victims = [min(s, key=priority.index)] if ref and priority else s
        return set().union(*(legal(s - {i}, ref) for i in victims))

    def actions(s, x, ref):
        a = s | {x}
        for t in sorted(legal(a, ref), key=sorted):
            yield t, f[x] + h[x] * (x in s) + fee(a - t)

    transitions = []
    for s, m in states:
        choices = []
        for x in labels:
            for mm, pay_m in actions(m, x, True):
                responses = []
                for ss, pay_x in actions(s, x, False):
                    responses.append((index[ss, mm], q * pay_x - p * pay_m))
                    stats["edges"] += 1
                    stats["multi"] += len((s | {x}) - ss) > 1
                choices.append(responses)
        transitions.append(choices)

    v = [p * h[i] + (p - q) * f[i] for i in labels]
    d = [q * c[i] - v[i] for i in labels]
    cross = max(q * h[i] - (p - q) * f[i] for i in labels) <= p * min(c)
    sharp = uniform and min(d) > 0 and cross
    simple = uniform and min(d) > 0 and q * min(c) >= max(v)
    drained = [q * fee(s) - p * fee(m) for s, m in states]
    ceiling = [q * fee(s - m) for s, m in states]
    result = {}
    for paid in (False, True):
        start = [max(0, a) if paid else a for a in drained]
        lower = start[:]
        n = 0
        while True:
            n += 1
            new = [
                max(base, max(min(z + lower[j] for j, z in moves) for moves in opts))
                for base, opts in zip(start, transitions)
            ]
            assert all(a <= b <= t for a, b, t in zip(lower, new, ceiling))
            if new == lower:
                break
            lower = new
        stats["max_rounds"] = max(stats["max_rounds"], n)
        result[paid] = lower
        for rank, (s, m) in enumerate(states):
            a, b = s - m, m - s
            gap = lower[rank]
            if not paid:
                assert gap == drained[rank] + sum(max(0, d[i]) for i in b)
                stats["drained"] += 1
            elif sharp:
                u = minimum_prefix([q * c[i] for i in a], [v[i] for i in b])
                assert gap == u
                stats["paid"] += 1
                if simple:
                    assert gap == q * fee(a) - sum(v[i] for i in b)
                    stats["simple"] += 1
                if 0 < gap and gap > q * fee(a) - sum(v[i] for i in b):
                    stats["interior"] += 1
            if paid and uniform:
                credit = [min(p * c[i], v[i], q * min(c)) for i in b]
                assert 0 <= gap <= q * fee(a) - sum(credit)
                stats["signed"] += 1
    if expected:
        s, m, reserve, naive = expected
        a, b = frozenset(s), frozenset(m)
        assert result[True][index[a, b]] == reserve
        assert minimum_prefix([q * c[i] for i in a - b], [v[j] for j in b - a]) == naive
        assert naive != reserve
        stats["counterexamples"] += 1
    stats["games"] += 1
    stats["fixed"] += priority is not None


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = Random(482113)
    stats = Counter()
    for i in range(120):
        n = rng.randrange(3, 6)
        k = rng.randrange(1, n)
        f = [rng.randrange(0, 5) for _ in range(n)]
        h = [rng.randrange(0, 8) for _ in range(n)]
        p, q = rng.choice([(1, 1), (2, 1), (9, 8), (5, 3)])
        c = [rng.randrange(x, 25) for x in h]
        size = [1] * n
        if i % 4 == 0:
            size = [rng.randrange(1, 4) for _ in range(n)]
        if i % 4 == 1:
            c = [rng.randrange(30, 100) for _ in range(n)]
        if i % 4 == 2:
            c = [
                max(max(h), (p * h[j] + (p - q) * f[j]) // q + 1) + rng.randrange(4)
                for j in range(n)
            ]
        order = rng.sample(range(n), n) if i % 3 == 0 else None
        audit(f, h, c, p, q, size, k, stats, order)
    # Some requests in B have zero additional drained liability.
    audit([0, 0], [0, 1], [100, 2], 2, 1, [1, 1], 1, stats, expected=([0], [1], 96, 98))
    # One common file has a cheap destage relative to an X-only hit.
    audit(
        [0] * 3,
        [20, 0, 30],
        [50, 1, 70],
        2,
        1,
        [1] * 3,
        2,
        stats,
        expected=([0, 1], [1, 2], 18, 0),
    )
    # A positive intermediate prefix strictly beats either endpoint.
    audit([0] * 4, [1, 2, 1, 10], [10, 11, 12, 23], 2, 1, [1] * 4, 2, stats)
    assert stats["interior"] and stats["multi"] and stats["fixed"]
    print(dict(stats))


if __name__ == "__main__":
    main()
