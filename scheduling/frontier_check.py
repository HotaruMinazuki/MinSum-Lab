"""Independent rational lower certificate audit on a full unit cube."""

import json
from fractions import Fraction as F
from math import factorial
from functools import cache
from pathlib import Path


@cache
def expneg(x):
    assert 0 <= x <= 4
    low = sum((-x) ** j / factorial(j) for j in range(34))
    return low, low + x**34 / factorial(34)


def check(file, extended=False):
    K, L, n, N, rows = json.loads(Path(file).read_text(encoding="ascii"))
    C = F("1.2647" if extended else "1.263")
    stages = 32768 if extended else 1024
    prec = 10**12 if extended else 10**10
    denom = 10**7 if extended else 1000
    Q = K * (L + 1)
    S = Q + L
    assert (K, L, n, N) == ((4, 3, 10**7, 4 * 10**7) if extended else (4, 3, 50, 70))
    assert len(rows) == (38 if extended else 23)
    assert 1 < C < F(3, 2)
    r = [F(row[0], denom) for row in rows]
    d = [F(row[1], 1000) for row in rows]
    cut = [row[2] for row in rows]
    G = [[F(t, prec) for t in row[3]] for row in rows]
    Dl, Dh = [], []
    terminal = []
    for i in range(len(rows)):
        assert 0 <= cut[i] <= N and 0 <= d[i] <= F(1, 2)
        assert F(1, 2) <= r[i] <= F(781, 1000) and d[i] <= F(39, 100)
        lo, hi = expneg(F(cut[i], n))
        Dl.append(d[i] * (1 - hi))
        Dh.append(d[i] * (1 - lo))
        assert 0 <= Dl[i] <= Dh[i] <= F(22, 100)
        assert d[i] <= 1 - r[i] + r[i] * Dl[i]
        f = G[i]
        assert len(f) == S + 1
        assert all(t >= 0 for t in f[1:Q]) and f[Q] + C >= 0
        terminal.append(
            f[0]
            + max(0, sum(f[1 : Q + 1]))
            + sum(max(0, t) for t in f[Q + 1 :])
            + (C - 1) * Dh[i]
        )
    assert G[0][0] == 0 and Dh[0] == 0
    pieces = 0
    floors = []
    for i, row in enumerate(rows):
        R = r[i]
        gap = [-t for t in G[i]]
        gap[0] += 1 + (1 - C) / R - C * R
        pos = 0
        Xhi = F(0)
        for length, j, *support in row[4]:
            assert length > 0 and pos + length <= N + 1 and 0 <= j < len(rows)
            assert len(support) % 2 == 0
            ma = dict(zip(support[::2], support[1::2], strict=True))
            assert len(ma) * 2 == len(support)
            assert all(1 <= m <= q <= Q for q, m in ma.items())
            b = 1 - R
            assert Dh[j] <= b
            Jl, Jh = min(b, Dl[j]), min(b, Dh[j])
            assert Jh <= R * (1 - Dh[i])
            f = G[j]
            # Lower affine bound, last coefficient multiplies the positive wait X.
            a = [F(0)] * (S + 2)
            a[0] = f[0] + (C - 1) * Jl - (2 - C) * Dh[j]
            for idx in range(1, L + 1):
                a[Q + idx - 1 if idx > 1 else 0] += R * f[Q + idx]
            for q, m in ma.items():
                k, idx = divmod(m - 1, L + 1)
                k += 1
                z = f[q] + (C if q == Q else 0)
                if m > 1:
                    a[m - 1] += R * z
                a[Q] -= R * z
                a[Q + idx if idx > 0 else 0] += R * z
                a[-1] -= k * z
            assert a[-1] <= 0
            end = pos + length
            while pos < end:
                stop = cut[i] if pos < cut[i] < end else end
                delta = d[i] if pos < cut[i] else F(0)
                assert 2 * delta + Jh <= 1
                rate = 1 - delta - Jl
                s, t = F(pos, n), F(stop, n)
                sl, sh = expneg(s)
                tl, th = expneg(t) if stop <= N else (F(0), F(0))
                pl, ph = sl - th, sh - tl
                assert 0 <= pl <= ph <= 1
                xmass = Xhi * ph + rate * (sh - (1 + t - s) * tl)
                assert xmass >= 0
                for idx in range(S + 1):
                    gap[idx] += a[idx] * (pl if a[idx] >= 0 else ph)
                gap[0] += a[-1] * xmass
                Xhi += rate * (t - s)
                pos = stop
                pieces += 1
        assert pos == N + 1
        floors.append(gap[0] + sum(min(t, 0) for t in gap[1:]))
    floor = F(18 if extended else 517, 10**6)
    cap = F(195 if extended else 193, 1000)
    assert min(floors) > floor
    assert max(terminal) < cap
    net = 1 - C - C / 10**8 + stages * (floor - F(2, 2**24) - 12 * C / 10**8) - cap
    assert net > 0
    return dict(
        target=str(C),
        segments=stages,
        states=len(rows),
        pieces=pieces,
        floor_nano=int(10**9 * min(floors)),
        terminal_upper_nano=1 + int(10**9 * max(terminal)),
        finite_margin=str(net),
    )


def split_checks():
    """All overlapping old, insertion and terminal covers on tiny universes."""

    def covers(n):
        end = (1 << n) - 1
        for mask in range(1 << end):
            files = frozenset(i for i in range(1, end + 1) if mask & (1 << (i - 1)))
            union = 0
            for i in files:
                union |= i
            if union == end:
                yield files

    left, right = list(covers(2)), list(covers(3))
    tests = 0
    for old in (50, 53, 60, 70, 78):
        for first in (1, old // 3, old - 1):
            w = (first, old - first, 100 - old)
            price = [sum(x for i, x in enumerate(w) if f & (1 << i)) for f in range(8)]
            gap = {h: 100 - max(price[f] for f in h) for h in right}
            for initial in left:
                missing = old - max(price[f] for f in initial)
                for inserted in right:
                    u = sum(price[f] for f in inserted - initial) - w[-1]
                    if 7 in inserted:
                        assert u >= old
                        continue
                    for last in right:
                        W = sum(price[f] for f in last - inserted)
                        z = 100 * u + old * (W + min(22, gap[last]))
                        for d in (0, 39):
                            bill = z + old * (78 - d) * (len(last) - 1)
                            # Multiply (2) by 100*old. In the second case
                            # use the smallest D_i allowed by (1).
                            if u < missing:
                                assert bill >= 100 * (old - max(0, old + d - 100 - missing))
                            else:
                                assert bill >= old * (100 - d) + min(22 * old, 100 * missing)
                            tests += 1
    return tests


def witness_checks():
    """Rebuild every selected prefix witness, compare with an unrestricted stack DP."""
    from itertools import product

    K, L = 4, 3
    Q = K * (L + 1)
    tests = 0
    for seq in product(((1, 0), (1, 3), (3, 1), (7, 2), (6, 5)), repeat=5):
        weights = [4]
        V = [0] * (Q + 1)
        S = 0
        witnesses = [(((0,),), 0)] * (Q + 1)
        exact = {((0,),): 0}
        for t, (w, x) in enumerate(seq, 1):
            previous = sum(weights)
            weights.append(w)

            def retained(stack):
                return sum(weights[a] for f in stack for a in f)

            def build(stack, count):
                return stack[:count] + (tuple(a for f in stack[count:] for a in f) + (t,),)

            # Exact savings DP. Keep any prefix of the current stack.
            fresh = {}
            for stack, score in exact.items():
                for cnt in range(len(stack) + 1):
                    out = build(stack, cnt)
                    value = score + retained(stack[:cnt]) - cnt * x
                    fresh[out] = max(fresh.get(out, value), value)
            exact = fresh
            U = [0]
            best = [(build(witnesses[Q][0], 0), witnesses[Q][1])]
            for q in range(1, Q + 1):
                k, a = divmod(q - 1, L + 1)
                k += 1
                stack, oldscore = witnesses[q - 1]
                assert oldscore >= S + V[q - 1] - V[Q]
                cnt = sum(min(file) < t - a for file in stack)
                assert cnt <= k
                B = V[q - 1] - V[Q] + sum(weights[: max(0, t - a)]) - k * x
                out = build(stack, cnt)
                score = oldscore + retained(stack[:cnt]) - cnt * x
                assert score >= S + B
                assert score <= exact[out]
                U.append(max(U[-1], B))
                best.append((out, score) if B > U[-2] else best[-1])
                assert best[-1][1] >= S + U[-1]
                tests += 1
            V, witnesses = U, best
            S += V[Q]
            assert 0 <= V[Q] <= previous and S <= max(exact.values())
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ref = Path(__file__)
    result = dict(
        short=check(ref.with_name("frontier.json")),
        long=check(ref.with_name("long_frontier.json"), True),
        cover_checks=split_checks(),
        witness_checks=witness_checks(),
    )
    print(json.dumps(result, indent=2))
    assert result == json.loads(ref.with_name("frontier_check.log").read_text(encoding="ascii"))
