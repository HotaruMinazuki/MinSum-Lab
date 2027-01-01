"""Unrestricted cover DP, threshold tests, and synthetic-history accounting."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import json
from sim.full_quote import ThreeFrame, bracket, restart_points
from sim.action_game import union


@lru_cache(None)
def covers(U):
    return tuple(
        tuple(i for i in range(1, U + 1) if z >> (i - 1) & 1)
        for z in range(1 << U)
        if union(i for i in range(1, U + 1) if z >> (i - 1) & 1) == U
    )


@lru_cache(None)
def old_edges(V, U):
    return tuple(
        tuple((i, tuple(a for a in f if a not in old)) for i, old in enumerate(covers(V)))
        for f in covers(U)
    )


def dp(seq):
    values = [0]
    V = 0
    for new, tab in seq:
        U = V | new
        # Allow any reads and arbitrary redundancy.
        next_values = []
        for f, options in zip(covers(U), old_edges(V, U)):
            next_values.append(
                16 * len(f)
                + min(values[i] + sum(tab[z] for z in extra) for i, extra in options)
            )
        values = next_values
        V = U
        yield min(values)


def table(U, w, a, b):
    # A weighted sum and a weighted max, capped at a common upper bound.
    return [
        min(
            w,
            sum(a[i] for i in range(3) if s >> i & 1)
            + max([0] + [b[i] for i in range(3) if s >> i & 1]),
        )
        for s in range(U + 1)
    ]


def small_dp(rng, c):
    for W in (8, 16, 24, 25, 28, 32, 38, 39, 40, 44, 48, 52, 56, 60, 62):
        w = Q(W, 16)
        lo, hi = bracket(w)
        assert 0 <= hi - lo <= Q(1, 10**14)
        for _ in range(26):
            policy = ThreeFrame(w, hi)
            U = 0
            a = []
            b = []
            seq = []
            ticks = (0, rng.randint(1, 3), rng.randint(4, 6))
            for i in range(8):
                new = 0
                if i in ticks:
                    new = U + 1
                    U |= new
                    a.append(rng.choice((0, 0, rng.randrange(W + 1), W)))
                    b.append(rng.choice((0, rng.randrange(W + 1))))
                if i and rng.randrange(3) == 0:
                    a = [x if rng.randrange(2) else rng.randint(0, x) for x in a]
                    b = [x if rng.randrange(2) else rng.randint(0, x) for x in b]
                seq.append((new, table(U, W, a, b)))
            alg = 0
            files = ()
            U = 0
            for (new, p), opt in zip(seq, dp(seq)):
                cur = policy.step(new, [Q(x, 16) for x in p])
                U |= new
                assert union(cur) == U
                alg += 16 * len(cur) + sum(p[z] for z in cur if z not in files)
                files = cur
                c["visible_prefixes"] += 1
                c["third_frame_deferrals"] += policy.phase == 2
                assert alg <= (1 + hi) * opt
            c["dp_traces"] += 1


def restart_test(rng, c):
    for _ in range(240):
        size = rng.randint(3, 28)
        births = [
            Q(rng.choice((0, 1, 2, 9, 1000, 1 << 40)), rng.choice((1, 3, 7)))
            for i in range(size)
        ]
        # A fixed-additive instance, overlapping and reborn sets allowed.
        real = []
        old = set()
        for t in range(size):
            U = (1 << (t + 1)) - 1
            f = {s for s in sorted(old) if rng.randrange(2)}
            f.add((U ^ union(f)) | rng.randint(0, U))
            if rng.randrange(3) == 0:
                f.add(rng.randint(1, U))
            real.append(f)
            old = f

        def price(mask):
            return sum(b for i, b in enumerate(births) if mask >> i & 1)

        full = [0]
        for v in births:
            full.append(full[-1] + v)
        K = rng.randrange(1, 12)
        charge = 0
        for j in range(K):
            starts = list(restart_points(births, K, j)) + [(size, None)]
            assert starts[0][0] == 0
            for (a, m), (z, _) in zip(starts, starts[1:]):
                assert z - a + int(a > 0) <= m
                charge += (1 + full[a]) if a else 0
                # All pre-existing runs are replaced by the synthetic union.
                pre = real[a - 1] if a else set()
                marker = (1 << a) - 1
                shadow = {marker} if marker else set()
                inherited = set(pre)
                for f in real[a:z]:
                    inherited &= f
                    g = (f - inherited) | ({marker} if inherited else set())
                    assert union(g) == union(f) and len(g) <= len(f)
                    assert price(union(g - shadow)) <= sum(price(s) for s in f - pre)
                    assert g - shadow <= f - pre
                    c["translated_frames"] += 1
                    pre = f
                    shadow = g
        assert charge <= 2 * (full[-1] + size)
        c["restart_traces"] += 1


def cap_events(c):
    # Hypergeometric sampling in the capped reduction.
    for n in range(1, 19):
        for z in range(n + 1):
            for j in range(n + 1):
                h = [
                    Q(comb(j, a) * comb(n - j, z - a), comb(n, z)) for a in range(min(j, z) + 1)
                ]
                mu = Q(j * z, n)
                assert sum(h) == 1 and sum(a * p for a, p in enumerate(h)) == mu
                assert sum((a - mu) ** 2 * p for a, p in enumerate(h)) <= j
                c["hypergeom"] += 1
    for mass, k in product(range(1, 14), range(1, 10)):
        for a in range(mass + 1):
            for b in range(0, 2 * mass + 1):
                # Token is one unit, surviving real volume is a/k.
                alive = Q(a, k)
                total = Q(mass, k)
                left = min(b, a // k)
                assert left <= alive
                assert abs(alive - left) + abs(total - alive - (b - left)) <= abs(total - b) + 2
                c["floor_retirements"] += 1


def run():
    rng = Random(707829)
    c = Counter()
    small_dp(rng, c)
    restart_test(rng, c)
    cap_events(c)
    assert c["third_frame_deferrals"] > 0
    return dict(c)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    expected = Path(__file__).with_suffix(".json")
    assert json.loads(expected.read_text(encoding="utf8")) == data
