"""Independent finite stress tests for MULTILEVEL and DOUBLING_DISCOUNT.

Uses only Python's standard library. The nested thresholds are deliberately
small so that finite streams exercise the same projection lemmas. All suffix
paths are enumerated on small instances, including suboptimal ones. The
discount test uses a rational surrogate of a top layer, while the two
inequalities it tests use exact interval optima and exact rational progress.
This is not a numerical verification of the asymptotic cutoffs.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
import json
from pathlib import Path
from random import Random


def volume(d, t):
    return comb(d + t, d) - 1


def all_stacks(n, k, prefix=((),)):
    # Files are pairs of inclusive birth indices. A new file always gains
    # the current batch, so its right endpoint identifies its creation.
    i = len(prefix) - 1
    if i == n:
        yield prefix
        return
    old = prefix[-1]
    for keep in range(min(len(old), k - 1) + 1):
        start = 0 if not keep else old[keep - 1][1] + 1
        new = old[:keep] + ((start, i),)
        yield from all_stacks(n, k, prefix + (new,))


def nested_blocks(weights, thresholds):
    # Return (first batch, last interior batch, preceding sibling's start).
    # Empty interiors count in the global parity, but have no charge.
    parents = [(0, len(weights))]
    for size in thresholds:
        row = []
        for lo, hi in parents:
            last = None
            mass = 0
            start = lo
            for t in range(lo, hi):
                mass += weights[t]
                if mass >= size:
                    row.append((start, t - 1, last))
                    mass = 0
                    last, start = start, t + 1
            if start < hi:
                row.append((start, hi - 1, last))
        yield size, len(parents), row
        parents = [(lo, end + 1) for lo, end, _ in row if lo <= end]


def sample_test(weights, path, thresholds, stats):
    n = len(weights)
    k = max(map(len, path))
    writes = [0] * n
    for current in path[1:]:
        a, b = current[-1]
        for t in range(a, b + 1):
            writes[t] += 1
    total = sum(w * r for w, r in zip(weights, writes))
    for size, nparents, row in nested_blocks(weights, thresholds):
        events = []
        for seq, (start, end, prev) in enumerate(row):
            if end < start:
                continue
            old = set(path[start])
            held = old.intersection(*(path[t + 1] for t in range(start, end + 1)))
            s = len(held)
            assert sum(a < start for a, b in path[end + 1]) <= s + 1
            for t in range(start, end + 1):
                assert sum(b >= start for a, b in path[t + 1]) <= k - s
            stats["nonempty_interiors"] += 1
            if prev is None:
                events.append((seq, s, end, None))
                continue
            assert sum(weights[prev:start]) >= size
            rep = min(range(prev, start), key=writes.__getitem__)
            if events and events[-1][2] >= rep:
                stats["unsafe_adjacent_samples_without_parity"] += 1
            events.append((seq, s, end, rep))
        for cap in range(1, k + 1):
            bad = [v for v in events if v[1] < cap]
            if not bad:
                continue
            stats["bad_block_counts"] += 1
            for parity in (0, 1):
                selected = [
                    (end, rep)
                    for seq, s, end, rep in bad
                    if rep is not None and seq % 2 == parity
                ]
                if not selected:
                    continue
                stats["parity_samples"] += 1
                if len(selected) > 1:
                    stats["multiframe_samples"] += 1
                reps = [rep for _, rep in selected]
                previous = -1
                prior = set()
                counted = Counter()
                for end, rep in selected:
                    assert previous < rep <= end
                    previous = end
                    projected = {
                        tuple(r for r in reps if a <= r <= b) for a, b in path[end + 1]
                    }
                    projected.discard(())
                    assert len(projected) <= cap
                    for item in projected - prior:
                        counted.update(item)
                    prior = projected
                for r in reps:
                    assert counted[r] <= writes[r]
                for j, times in enumerate(sorted(writes[r] for r in reps), 1):
                    assert j <= volume(cap, times)
            for u in range(1, min(n, 4) + 1):
                assert len(bad) <= nparents + 2 * volume(cap, u) + total // (u * size)


def check_samples():
    stats = Counter()
    for n in (6, 7):
        for path in all_stacks(n, 5):
            for weights in product((1, 5), repeat=n):
                sample_test(weights, path, (12, 5, 2), stats)
                stats["exhaustive_cases"] += 1
    rng = Random(5021207)
    for _ in range(500):
        n = rng.randint(20, 95)
        k = rng.randint(2, 12)
        weights = [rng.choice((1, 1, 1, 2, 8, 31)) for _ in range(n)]
        path = [()]
        for i in range(n):
            keep = rng.randint(0, min(k - 1, len(path[-1])))
            start = 0 if not keep else path[-1][keep - 1][1] + 1
            path.append(path[-1][:keep] + ((start, i),))
        sample_test(weights, path, (128, 32, 8, 2), stats)
        stats["seeded_cases"] += 1
    assert stats["multiframe_samples"] > 0
    assert stats["unsafe_adjacent_samples_without_parity"] > 0
    return stats


@cache
def price(k):
    # Approximate d_(k-1) from above using a positive Taylor sum.
    scale = 10**35

    def ceil_scaled(v):
        return F(-(-v.numerator * scale // v.denominator), scale)

    def lower_exp(x):
        p = s = F(1)
        for i in range(1, 61):
            p *= x / i
            s += p
        return s

    c = F(1)
    for j in range(2, k):
        c = ceil_scaled(c + c / (lower_exp(c) - 1))
    beta0 = ceil_scaled(1 / (lower_exp(c) - 1))
    zeta = F(1, k**20)
    return c, beta0 * (1 - zeta), zeta


def check_cut(k, w, stats):
    n = len(w)
    assert w[0] > 0
    mass = [0]
    for x in w:
        mass.append(mass[-1] + x)

    # E_d([a,t]) excludes first writes. The last batch never figures
    # in the recurrence with a positive coefficient.
    @cache
    def E(d, a, t):
        if t <= a:
            return 0
        if d == 1:
            return sum(mass[x] - mass[a] for x in range(a + 1, t + 1))
        return min(
            E(d, a, m - 1) + mass[m] - mass[a] + E(d - 1, m + 1, t) for m in range(a, t + 1)
        )

    c, beta, zeta = price(k)
    C = c * (1 + beta)
    cost = F(0)
    growth = F(0)
    crossing = [F(0)] * n
    prefix = [F(0)]
    pairs = []
    for i in range(n):
        z = F(0)
        if i:
            for a in range(i - 1, 0, -1):
                g = (
                    E(k - 1, a, i)
                    - E(k - 1, a, i - 1)
                    - E(k - 1, a + 1, i)
                    + E(k - 1, a + 1, i - 1)
                )
                assert g >= 0
                if not g:
                    continue
                y = prefix[i] - prefix[a] + z
                if y >= 1:
                    alpha = delta = F(0)
                else:
                    alpha = min(F(g), mass[i] * (1 - y) / C)
                    delta = c * alpha * (beta + y) / (mass[i] - c * alpha)
                assert mass[i] * delta + c * g * max(0, 1 - y - delta) == C * alpha
                z += delta
                for s in range(a, i + 1):
                    crossing[s] += alpha
                pairs.append((a, i, g, alpha))
                stats["positive_differences"] += 1
            eta = min(1 - z, F(w[i], mass[i]))
            z += eta
            growth += mass[i] * eta
            cost += mass[i] * z
        assert 0 <= z <= 1
        prefix.append(prefix[-1] + z)
    assert sum(v[3] for v in pairs) <= E(k, 0, n - 1)
    remaining = sum(c * g * max(0, 1 - prefix[t + 1] + prefix[a]) for a, t, g, _ in pairs)
    assert cost + remaining <= growth + C * E(k, 0, n - 1)
    for s in range(1, n):
        assert crossing[s] <= mass[s]
        stats["cuts"] += 1
        a = next(i for i in range(1, s + 1) if prefix[s] - prefix[i] <= 16 * zeta)
        assert mass[s] - mass[a] + c * beta * E(k - 1, a, s - 1) <= mass[s] * (
            prefix[s] - prefix[a]
        )
        for t in range(s, n):
            assert E(k - 1, a, t) <= E(k - 1, a, s - 1) + mass[s] - mass[a] + E(k - 2, s + 1, t)
            if t > s:
                assert E(k - 2, s + 1, t) <= k**3 * (mass[t] - mass[s + 1] + E(k - 1, s + 1, t))
            stats["bridges"] += 1
    E.cache_clear()


def check_prices():
    stats = Counter()
    for first in (1, 10**25):
        for tail in product((0, 1, 7), repeat=7):
            check_cut(5, (first,) + tail, stats)
            stats["exhaustive_cases"] += 1
    rng = Random(5021208)
    for _ in range(125):
        k = rng.randint(5, 10)
        n = rng.randint(k + 5, 2 * k + 6)
        weights = [rng.choice((1, 10**26))]
        weights += [rng.choice((0, 0, 1, 2, 20, 1000, 10**6)) for _ in range(n - 1)]
        check_cut(k, weights, stats)
        stats["seeded_cases"] += 1
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    report = {"projection": check_samples(), "discount": check_prices()}
    path = Path(__file__).with_name("logs") / "check_nested.json"
    assert report == json.loads(path.read_text(encoding="utf8"))
    print(json.dumps(report, sort_keys=True, indent=2))
