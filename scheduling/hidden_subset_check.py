"""A hidden-subset Yao distribution. Exact arithmetic only."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial
import json
from pathlib import Path

# width, rounds, new-to-old price ratio, switch, target, scale, cutoff
CLAIMS = [
    (6, 25, Q(1), "0.52", "1.3", 10**6, 24),
    (8, 240, Q(1), "0.52", "1.31", 10**7, 26),
    (18, 3000, Q(1), "0.52", "1.3127", 10**8, 30),
    (10, 8, Q(17, 16), "0.507", "1.3", 10**6, 24),
    (12, 22, Q(17, 16), "0.507", "1.31", 10**7, 26),
    (20, 130, Q(17, 16), "0.507", "1.31289", 10**8, 32),
    (28, 220, Q(17, 16), "0.507", "1.312897", 10**11, 40),
]


def exp_neg(t):
    assert isinstance(t, Q) and 0 < t <= 2
    lo = sum((-t) ** i / factorial(i) for i in range(24))
    hi = lo + t**24 / factorial(24)
    assert 0 < lo < hi < 1
    return lo, hi


def estimate(n, m, v, alpha, r, N, R):
    assert n % 2 == 0 and 1 <= v < 2 and 1 < r < 2
    P = 1 + v
    K = 1 + v / 2
    t = v / K
    p = 1 - t
    assert K * alpha < 1 and 0 < alpha < 1 and R > 3 and t * v / 2 + p * P == 1
    assert K + v / 2 == P and v / 2 <= 1
    lo, hi = exp_neg(alpha)
    Llo = p * (K + v * lo / 2)
    Lhi = p * (K + v * hi / 2)
    qlo = 1 - p * hi
    qhi = 1 - p * lo
    cut = (1 + alpha * v / 2) / P
    assert alpha < cut < R
    cap = Lhi - p * P * exp_neg(cut)[0]
    h2 = v / 2 * (1 - exp_neg(Q(2))[0])
    U = v + Llo + 1 + v * qlo * (1 - Q(1, 2 * comb(n, n // 2)))
    V = v + Lhi + cap + qhi * (v / 2 + h2)
    gross = U - r * V - Q(12, 2**R)
    mass = sum(v**j for j in range(m))
    gap = mass * gross + (1 - r) * (1 + Q(1, N)) - 8 * r * m / N
    assert isinstance(gap, Q) and gap > 0 and gross > 0
    return {
        "width": n,
        "rounds": m,
        "factor": str(v),
        "strict": str(r),
        "nonempty_at_most": 1 + 2 * m,
        "subsets": comb(n, n // 2),
        "gross_floor_1e12": int(gross * 10**12),
        "total_gap_floor_1e12": int(gap * 10**12),
    }


def prices(v):
    # An initial group and two rounds with changes only on insertions. Bits 0,1: old.
    # 2,3: new. 4: reveal. 5,6: next group. 7: second reveal.
    def ordinary(s, a, b, h):
        return int(bool(s & a)) if not s & b else v + int((s & a).bit_count() > h)

    def exposed(s, a, b):
        return v if s & b else int(bool(s & a))

    frames = [
        (3, lambda s: int(bool(s & 3))),
        (15, lambda s: ordinary(s, 3, 12, 1)),
        (31, lambda s: exposed(s, 1, 12)),
        (127, lambda s: v * ordinary(s, 12, 96, 1)),
        (255, lambda s: v * exposed(s, 4, 96)),
    ]
    static = {}
    previous = {}
    count = 0
    for universe, f in frames:
        cur = {s: f(s) for s in range(universe + 1)}
        for s, x in cur.items():
            assert x >= 0
            if s in previous:
                assert x <= previous[s]
            if s not in static:
                static[s] = x
            assert static[s] >= x
        previous = cur
        for s, x in cur.items():
            for t, y in cur.items():
                assert max(x, y) <= cur[s | t] <= x + y
                assert static[s | t] <= static[s] + static[t]
                count += 1
            for old, _ in frames:
                assert static[s & ~old] <= static[s]
    return count


def families():
    return [frozenset(i for i in range(1, 8) if mask >> (i - 1) & 1) for mask in range(128)]


def full(f):
    return any((a | b | c) == 7 for a in f for b in f for c in f)


def audit(v):
    # Three projected heads: a surviving old record, a fresh record, the reveal.
    # Every active head carried by an old file is free. The reveal must be new.
    fs = families()
    covers = [f for f in fs if full(f)]
    before = [
        f for f in fs if all(s < 4 for s in f) and any((a | b) == 3 for a in f for b in f)
    ]
    price = [v if z & 2 else int(bool(z & 1)) for z in range(8)]
    count = 0
    for pre in before:
        for last in covers:
            bill = sum(price[z] for z in last - pre) + v / 2 * (len(last) - 1)
            assert bill >= (v / 2 if 3 in pre else v)
            count += 1
    # Main wait for width two only: no pre-existing projected full file.
    for s in (1 + v / 2, 1 + v):
        for last in covers:
            # Bits 0,1 are two old records. Bit 2 is a fresh record.
            # A pair-only cheap guess may be free, a triple can never be free.
            assert 7 in last or len(last) >= 2
            extra = (1 + v if 7 in last else 0) + s * (len(last) - 1)
            assert extra + (1 + v - s) >= 1 + v
            count += 1
    return count


def hits():
    terms = 0
    for n in (2, 4, 6, 8, 10):
        a = [sum(1 << i for i in p) for p in combinations(range(n), n // 2)]
        for z in range(1 << n):
            if z.bit_count() > n // 2:
                continue
            assert sum(s & z == s for s in a) <= 1
            terms += len(a)
    return terms


def run():
    return {
        "cases": [estimate(n, m, v, Q(a), Q(r), N, R) for n, m, v, a, r, N, R in CLAIMS],
        "price_pairs": sum(prices(v) for v in (Q(1), Q(17, 16))),
        "projected": sum(audit(v) for v in (Q(1), Q(17, 16))),
        "guesses": hits(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    result = run()
    print(json.dumps(result, indent=2))
    path = Path(__file__).with_suffix(".json")
    assert json.loads(path.read_text(encoding="utf8")) == result
