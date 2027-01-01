"""Discrete optima, circular samples, and unrestricted cover checks.

Run with python -B -m sim.check_arrival_phases. No third-party packages.
"""

import copy
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from random import Random
import json
from sim.arrival_phases import Episode, Coupled, rates, det_feasible, rnd_feasible
from sim.check_full_quote import dp


def single(c, rng):
    # Every finite cap policy is played against constant and decreasing quotes.
    for w in [
        0,
        10,
        11,
        13,
        15,
        17,
        18,
        19,
        20,
        22,
        28,
        30,
        37,
        40,
        41,
        50,
        65,
        80,
        100,
        135,
        240,
        415,
    ]:
        W = Q(w, 10)
        D, x = rates(W)
        for r, f in [(D, det_feasible), (x, rnd_feasible)]:
            assert f(W, r) and (not r or not f(W, r - Q(1, 10**12)))
            c["tight_rate_endpoints"] += 1
        for j in range(130):
            z = w if j % 2 else rng.randint(0, w)
            y = 0 if j % 5 == 0 else rng.randint(0, z)
            p, b = Q(z, 10), Q(y, 10)
            h = p - b
            test = Episode(b, p, (D, x))
            old = False
            F = Q(0)
            online = mean = 0
            for k in range(10 + int(W)):
                if j % 3 and k and rng.randint(0, 4) == 0:
                    z = rng.randint(0, z)
                quote = Q(z, 10)
                all_in, f = test.step(quote)
                assert f >= F and (not old or all_in)
                # Pay for files exactly at the first transition.
                if k == 0:
                    online = p if all_in else b
                    mean = b + (p - b) * f
                else:
                    online += quote * (all_in and not old)
                    mean += quote * (f - F)
                online += 2 - int(all_in)
                mean += 2 - f
                h = min(h, k + quote)
                opt = b + k + 1 + min(k + 1, h)
                assert online <= (1 + D) * opt and mean <= (1 + x) * opt
                F, old = f, all_in
                c["single_prefixes"] += 1


def union(f):
    u = 0
    for a in f:
        u |= a
    return u


def play(policy, seq, c):
    """All arc intervals, even intervals of very small probability."""
    cuts = {Q(0), Q(1)}
    expected = []
    before = None
    U = 0
    for new, tab in seq:
        U |= new
        prob = policy.step(new, lambda f: Q(tab[f], 16))
        cuts.update((policy.start, (policy.start + prob) % 1))
        if new:
            c["new_batches"] += 1
            c["raised"] += prob > policy.q0
            c["triple"] += policy.triple > 0
        points = sorted(cuts)
        mass = cost = Q(0)
        for left, h in zip(points, points[1:]):
            mid = (left + h) / 2
            f = policy.files(mid)
            g = before.files(mid) if before else ()
            assert union(f) == U and all(f)
            full = ((mid - policy.start) % 1) < prob
            if full:
                assert f == (U,)
                mass += h - left
            elif not new:
                assert f == g
            elif len(g) == 1:
                assert f == (g[0], new)
            else:
                assert f == (g[0], g[1] | new)
            cost += (h - left) * (16 * len(f) + sum(tab[z] for z in f if z not in g))
            c["circle_intervals"] += 1
        assert mass == prob
        expected.append(cost)
        before = copy.copy(policy)
    return expected


def episodes(seq):
    start = []
    U = 0
    for t, (new, p) in enumerate(seq):
        U |= new
        if new:
            start.append((t, U))
    out = []
    for j, (i, U) in enumerate(start):
        n = start[j + 1][0] if j + 1 < len(start) else len(seq)
        new, p = seq[i]
        # Minimum subject only to the first occurrence of a full file.
        b = p[new]
        h = min(16 * (n - i), p[U] - b, min(16 * (k - i) + seq[k][1][U] for k in range(i, n)))
        out.append((i, n, b + 16 * (n - i) + h))
    return out


@lru_cache(None)
def volumes(U):
    # File bit i stands for the subset i+1. All families are allowed.
    mask = [0] * (1 << U)
    for k in range(1, len(mask)):
        b = k & -k
        mask[k] = mask[k - b] | b.bit_length()
    return mask


def all_dp(seq, mult):
    """Offline cost in sixteenths for arbitrary frame multipliers.
    A min-plus transform over file bits prices every pair of successive
    covering families without forming the quadratic transition matrix.
    """
    inf = 10**10
    data = [0]
    U = 0
    for (new, tab), w in zip(seq, mult):
        U |= new
        n = 1 << U
        data.extend([inf] * (n - len(data)))
        for j in range(U):
            d = 1 << j
            pay = w * tab[j + 1]
            for lo in range(0, n, 2 * d):
                for a in range(lo, lo + d):
                    b = a + d
                    i, k = data[a], data[b]
                    if k < i:
                        data[a] = k
                    elif i + pay < k:
                        data[b] = i + pay
        v = volumes(U)
        for a in range(n):
            if v[a] == U:
                data[a] += w * 16 * a.bit_count()
            else:
                data[a] = inf
        yield min(data)


def local_charge(seq, mean, x, c):
    # Test (7) against every comparison path at the end of each episode.
    groups = episodes(seq)
    for i, (a, b, base) in enumerate(groups):
        coeff = [0] * b
        cost = 0
        for j, v in enumerate([87, 22, 3]):
            if i < j:
                break
            left, h, ref = groups[i - j]
            coeff[left:h] = [v] * (h - left)
            cost += v * ref
        minimum = list(all_dp(seq[:b], coeff))[-1]
        assert minimum >= cost
        assert 100 * (sum(mean[a:b]) - (1 + x) * base) <= minimum - cost
        c["weighted_episodes"] += 1


def history(weights, ticks, w, n, rng=None):
    z = []
    U = 0
    seq = []
    for t in range(n):
        new = 0
        if t in ticks:
            new = U + 1
            U |= new
            z.append(weights[len(z)])
        if rng and t and rng.random() < 0.25:
            z = [a if rng.random() < 0.65 else rng.randint(0, a) for a in z]
        # Additive prices capped at w are monotone and subadditive.
        seq.append(
            (new, [min(w, sum(a for j, a in enumerate(z) if m >> j & 1)) for m in range(U + 1)])
        )
    return seq


def coupled(c, rng):
    for w in (12, 16, 17, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32):
        W = Q(w, 16)
        x = rates(W)[1]
        for j in range(24):
            y = w if j % 2 else rng.randint(1, w)
            weights = [y, rng.randint(0, 6), rng.randint(0, 4)]
            ticks = [0, 1 if j % 3 else 2, 2 if j % 3 else rng.randint(3, 6)]
            seq = history(weights, ticks, w, 7, rng)
            alg = play(Coupled(W, x), seq, c)
            answers = list(dp(seq))
            assert answers == list(all_dp(seq, [1] * len(seq)))
            for t, opt in enumerate(answers):
                assert sum(alg[: t + 1]) <= (1 + x) * opt
                c["all_cover_prefixes"] += 1
            local_charge(seq, alg, x, c)
        c["capped_traces"] += 24

    for w, weights, drop in [
        (32, [32, 1, 1, 0], None),
        (32, [32, 2, 1, 0], 0),
        (32, [32, 1, 0, 0], 5),
        (31, [31, 1, 2, 1], None),
        (32, [31, 3, 0, 0], 0),
        (30, [30, 0, 0, 0], 6),
    ]:
        W = Q(w, 16)
        x = rates(W)[1]
        seq = history(weights, [0, 1, 2, 3], w, 4 + int(drop is not None))
        if drop is not None:
            seq[-1] = (0, [min(drop, v) for v in seq[-1][1]])
        alg = play(Coupled(W, x), seq, c)
        for t, opt in enumerate(all_dp(seq, [1] * len(seq))):
            assert sum(alg[: t + 1]) <= (1 + x) * opt
            c["four_record_prefixes"] += 1
        local_charge(seq, alg, x, c)

    # Capped additive stream. Select disjoint pairs of consecutive batches.
    # On each pair after the initial anchor, offline spending above the two
    # split baselines is at least the first batch price (Section 5).
    for w in (29, 30, 31, 32):
        W = Q(w, 16)
        x = rates(W)[1]
        total = prior = older = baseline = edge_a = edge_b = 0
        policy = Coupled(W, x)
        for t in range(1500):
            new = 1 << t
            b = rng.randint(0, 3) if t else w
            price = {new: b}
            if t:
                price[policy.last | new] = min(w, b + prior)
                price[policy.last | policy.penult | new] = min(w, b + prior + older)
            price[policy.U | new] = w
            q = policy.step(new, lambda f: Q(price[f], 16))
            if t:
                assert 1 - q - policy.q1 - policy.q2 < policy.q0
                residual = prior * policy.pair + older * policy.triple
                assert (16 + b) * (q - policy.q0) == residual
                total += 32 + b + (w - b - 16) * q + residual
            else:
                total += w + 16
            baseline += 32 + b if t else w + 16
            if t >= 2:
                edge_a, edge_b = edge_b, max(edge_b, edge_a + prior)
            assert total <= (1 + x) * (baseline + edge_b)
            older, prior = prior, b
            c["streaming_frames"] += 1
        assert edge_b > 0


def run():
    rng = Random(7120309)
    c = Counter()
    single(c, rng)
    coupled(c, rng)
    assert c["raised"] and c["triple"]
    return dict(c)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == data
