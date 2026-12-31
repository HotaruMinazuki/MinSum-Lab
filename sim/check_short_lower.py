"""Finite verification of the two-host map and the grouped lower bound.

The small layout trees exercise every transition, including reset at a
group boundary. Their truncated lengths are intentionally tiny. The
theorem's actual parameters are checked algebraically, without expanding
all histories in its exponentially long support.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from random import Random

from .bounded_ratio import refined_layers
from .exact import cover_dp

LOG = Path(__file__).with_name("logs") / "short_lower.json"


def singleton(i):
    return frozenset([i])


def cover(*files):
    return frozenset(files) - {frozenset()}


def payload(weights, file):
    return sum((weights[i] for i in file), F())


def bill(weights, prev, now):
    return sum((payload(weights, g) for g in now - prev), F())


def verify(weights, path, start, n, k, st, begin=frozenset()):
    active = frozenset().union(*begin)
    last = begin
    cost = F()
    assert len(path) == n
    for i, now in enumerate(path, start):
        active = active | {i}
        assert frozenset().union(*now) == active
        assert len(now) <= k and frozenset() not in now
        cost += bill(weights, last, now)
        last = now
        st["verified_snapshots"] += 1
    return cost


def attach(files, b, x, old, extra):
    return frozenset(g | (old if b in g else frozenset()) |
                     (extra if x in g else frozenset()) for g in files)


def projection(files, keep):
    return cover(*(f & keep for f in files))


def all_families(ids, k):
    subsets = [frozenset(s) for n in range(1, len(ids)+1) for s in combinations(ids, n)]
    for m in range(1, k+1):
        for seq in combinations(subsets, m):
            if frozenset().union(*seq) == frozenset(ids):
                yield cover(*seq)


def map_checks(st):
    # Test all transitions on the same universe as well as insertion steps.
    w = [F(3), F(7), F(4), F(1, 3), F(1, 2)]
    eps = F(1, 8)
    B, H = singleton(3), singleton(4)
    for s in all_families((0, 1, 2), 2):
        for t in all_families((0, 1, 2), 2):
            before = attach(s, 0, 1, B, H)
            after = attach(t, 0, 1, B, H)
            assert bill(w, before, after) <= (1+eps)*bill(w, s, t)
            assert len(after) <= len(t)
            assert frozenset().union(*after) == frozenset(range(len(w)))
            st["two_host_pairs"] += 1
            if sum(map(len, t)) > 3:
                st["overlaps"] += 1
            for i in (0, 1, 2):
                keep = frozenset(range(3)) - singleton(i)
                left, right = projection(s, keep), projection(t, keep)
                assert bill(w, left, right) <= bill(w, s, t)
                if singleton(i) in t:
                    assert len(right) < len(t)
                    st["slots"] += 1
                st["projections"] += 1


def small_game(st):
    # Two files, a free principal, and one or two new zeros after b.
    # The chosen response is made before learning whether another zero follows.
    initial = cover(singleton(0))
    step = {n: tuple(all_families(tuple(range(n)), 2)) for n in range(2, 5)}
    for q in (2, 3, 5, 8, 13, 21):
        p = F(1, q)
        w = [F(1), p, F(0), F(0)]
        @lru_cache(None)
        def solve(n, prev):
            def value(now):
                x = bill(w, prev, now)
                if n == 4:
                    return x
                return x + (1 if n == 2 else 1-p)*solve(n+1, now)
            return min(map(value, step[n]))
        online = solve(2, initial)
        offline = sum(prob*(cover_dp(w[:n], 2).cost-1) for n, prob in ((3, p), (4, 1-p)))
        assert online >= 1-(1-p)**2
        assert online >= offline
        assert offline <= p+p*min(1, p)+(1-p)*min(1, 2*p)
        st["games"] += 1
        st["game_states"] += solve.cache_info().currsize


@dataclass
class Segment:
    begin: int
    end: int
    cheap: list
    chosen: list
    cost: F


def sample_tree(k, rng, stats, digest):
    # Small block length and sampled sibling counts; vary the offline rule
    # deliberately to test both branches even at deep, tiny scales.
    w = [F(1)]
    L, R, decay = 2, 64, F(1, 2048)
    eps = F(1, 16)

    def build(j, anchor, p):
        first = len(w)
        a = singleton(anchor)
        x = singleton(first)
        w.append(p*w[anchor] if j > 1 else F())
        if j == 1:
            return Segment(first, len(w), [cover(x)], [cover(a | x)], w[anchor])
        count = rng.randrange(2, 5)
        suffix, rent = [], [cover(a, x)]
        last = cover(x)
        cost_limit = w[first]
        for i in range(count):
            u = p * decay * R**(i % L) / R**(L-1)
            child = build(j-1, first, u)
            past = frozenset(range(first+1, child.begin))
            fresh = child.begin
            # No principal: the first new file survives through this subcall.
            for now in child.cheap:
                assert singleton(fresh) in now
                suffix.append(cover(x, *(g | past if fresh in g else g for g in now)))
            # With the principal, pay for a clean start once per group.
            if i and i % L == 0:
                B = x | past
                cost_limit += payload(w, B)
                stats["resets"] += 1
            else:
                B = next(g for g in last if first in g)
            H = past-B
            assert payload(w, B-x) <= eps*w[first]
            assert payload(w, H) <= eps*w[fresh]
            stats["two_nonempty"] += bool(B-x) and bool(H)
            if w[fresh] == 0:
                # At one slot every older zero is already in B.
                assert not H
                stats["zero_host"] += 1
            virt = cover(x)
            real = cover(B)
            for now in child.chosen:
                lifted = attach(now, first, fresh, B, H)
                assert len(lifted) <= len(now)
                assert bill(w, real, lifted) <= (1+eps)*bill(w, virt, now)
                virt, real = now, lifted
                rent.append(lifted | {a})
                stats["lifted_steps"] += 1
            last = real
            cost_limit += (1+eps)*child.cost
        end = len(w)
        length = end-first
        assert sum(w[first:end]) <= (1+eps)*w[first]
        cheap = [cover(x), *suffix]
        cb = verify(w, cheap, first, length, j, stats)
        assert cb <= w[first]+eps*w[anchor]
        buy = [cover(a | x)]
        buy.extend((now - {x}) | {a | x} for now in suffix)
        buy_cost = verify(w, buy, first, length, j, stats, cover(a))
        rent_cost = verify(w, rent, first, length, j, stats, cover(a))
        assert buy_cost == w[anchor] + cb
        assert rent_cost <= cost_limit
        # At several interior cuts test the takeover path explicitly.
        for cut in {first, end-1, rng.randrange(first, end)}:
            past = a | frozenset(range(first, cut+1))
            keep = frozenset(range(cut+1, end))
            tail = [cover(past)]
            tail += [cover(past, *projection(now, keep)) for now in cheap[cut-first+1:]]
            begin = rent[cut-first-1] if cut > first else cover(a)
            cost = verify(w, tail, cut, end-cut, j, stats, begin)
            assert cost <= (1+3*eps)*w[anchor]
            stats["takeovers"] += 1
        pick = bool(rng.getrandbits(1))
        chosen, value = (buy, buy_cost) if pick else (rent, rent_cost)
        stats["buy" if pick else "rent"] += 1
        digest.update(f"{first},{end},{value},{cost_limit}\n".encode())
        return Segment(first, end, cheap, chosen, value)

    s = build(k, 0, F(1, 32))
    m = len(w)+3
    w.extend([F()]*3)
    path = [cover(singleton(0)), *s.chosen]
    padded = frozenset(range(m-2))
    path += [cover(padded), cover(padded, singleton(m-2)),
             cover(padded, frozenset(range(m-2, m)))]
    cost = verify(w, path, 0, m, k, stats)
    assert cost == 1+s.cost+sum(w)
    integer = [int(m**3*v)+1 for v in w]
    charged = verify(integer, path, 0, m, k, stats) / m**3
    assert cost <= charged <= cost+F(k, m)
    assert min(integer) >= 1 and max(integer) <= m**3+1
    stats["padded"] += 1


def certificates(st):
    """Conservative rational lower ratios. Upper-bound the logarithm of m."""
    table = []
    for k in (3, 4, 5, 8, 12, 16, 32, 64, 128, 256, 512, 1024):
        eps = F(1, k**5)
        L, R, T = k**5, 8*k**5, k**2
        lam = F(1, k**(2*k+12))
        assert 2*k*lam <= eps and 3*k**(k+1)*lam <= eps
        assert F(2, R-1) <= eps
        # exp(-k) < (3/8)^k. Refined cost is within 2(k-1)/k^3 of d_k.
        alpha = (k-1)*(4*eps+F(3, 8)**k)
        beta = 16*k*eps
        assert alpha < 1
        d_low = refined_layers(k)[k].cost - F(2*(k-1), k**3)
        assert d_low > 0
        low = (1+T*(1-alpha))/(2+eps+F(k, T)+(1+eps)*T*(1/d_low+beta))
        def bits(n):
            return (n-1).bit_length()
        d_bits = bits(T*T*L) + (T-1)*bits(R) + (k-1)*(
            (2*k+12)*bits(k)+(L-1)*bits(R))
        m_bits = 1+bits(T)+(k-1)*(1+bits(k)+d_bits)
        assert m_bits <= 100*k**7*bits(k)
        table.append(dict(k=k, log2_length_at_most=m_bits,
                          ratio_at_least_millionths=int(low*10**6)))
        st["parameter_rows"] += 1
    return table


def run():
    st = Counter()
    digest = sha256()
    rng = Random(598135)
    map_checks(st)
    small_game(st)
    for k in range(2, 6):
        for _ in range(9):
            sample_tree(k, rng, st, digest)
    for field in ("buy", "rent", "resets", "overlaps", "slots", "two_nonempty", "zero_host"):
        assert st[field], field
    rows = certificates(st)
    return dict(counts=dict(st), parameters=rows, digest=digest.hexdigest())


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    data = run()
    if args.save:
        LOG.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n",
                       encoding="utf8", newline="\n")
    else:
        assert data == json.loads(LOG.read_text("utf8"))
    print(data["counts"], data["digest"])


if __name__ == "__main__":
    main()
