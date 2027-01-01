"""Rational cost and projected-cover audit for the three-arrival LSM lower bound."""

from fractions import Fraction as F
from math import factorial
from itertools import combinations
import json
from pathlib import Path


def exp_minus(x):
    assert isinstance(x, (F, int))
    x = F(x)
    assert 0 <= x <= 2
    lo = sum((-x) ** k / factorial(k) for k in range(20))
    hi = lo + x**20 / factorial(20)
    assert 0 < lo <= hi <= 1
    return lo, hi


def root_below(x, k):
    """Lower endpoint by exact bisection, checked by powering back."""
    scale = 10**20
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if F(mid, scale) ** k <= x:
            lo = mid
        else:
            hi = mid
    assert F(lo, scale) ** k <= x < F(hi, scale) ** k
    return F(lo, scale)


def bounds():
    alpha, beta = F(29, 100), F(27, 100)
    t, p, d = F(25, 57), F(32, 57), F(1, 2)
    a, k, D = F(3, 2), F(3, 4), F(43, 50)
    e1, e2 = F(23, 50), F(8, 25)
    assert t + p == 1 and t * D + 2 * p == a
    assert k * 2 + d == 2 and k * beta < d
    assert t * d / p == F(25, 64) and d * d + d * a == 1
    LC = F(2, 3) * (1 + e1 / 2 + 3 * e2 / 2)
    assert LC == F(57, 50)
    assert F(2, 3) * (2 + e1) == LC + d and LC + D == 2
    assert exp_minus(d)[0] > e1 > exp_minus(1)[1]
    assert exp_minus(2)[0] * e1 > e2**3
    ea0, ea1 = exp_minus(alpha)
    eb0, eb1 = exp_minus(beta)
    eg0 = t * d / p - (k + d - 1) * (1 - eb0)
    eg1 = t * d / p - (k + d - 1) * (1 - eb1)
    shift = (1 - k) * beta
    assert exp_minus(1 + shift)[0] > eg1 >= eg0 > F(1, 2**32)
    assert 0 < beta < d + shift
    LA0, LA1 = d * (1 + d * ea0), d * (1 + d * ea1)
    LB0, LB1 = p * (k + (1 - k) * eb0 + eg0), p * (k + (1 - k) * eb1 + eg1)
    assert LB0 > d
    QB0, QB1 = 1 - d * ea1, 1 - d * ea0
    QC0, QC1 = p * (1 - eb1), p * (1 - eb0)
    MA = LA1 - d * a * exp_minus((1 + d * alpha) / a)[0]

    def MB(x):
        return p * (k + (1 - k) * eb1 - exp_minus(x + shift)[0])

    MCh = F(2, 3) * (1 - exp_minus(d)[0])
    MC1 = F(2, 3) * (1 + e1 / 2 - a * root_below(e1 * exp_minus(2)[0], 3))
    assert F(2, 3) * F(9, 8) * (1 + F(1, 3)) == 1
    assert exp_minus(F(8, 9))[0] > F(1, 3)

    def delayed(x):
        return F(3, 4) * (1 - exp_minus(F(8, 9) * x)[0])

    UB = d + LB0 + 1 + t * (1 + 2 * LC) + QC0 * F(11, 4)
    VB = (
        d
        + LB1
        + MB(d)
        + MB(1)
        + t * (1 + LC + MC1 + 2 * MCh)
        + QC1 * (F(7, 4) + delayed(1) + delayed(d))
    )
    U = d + LA0 + 1 + QB0 * UB
    V = d + LA1 + MA + QB1 * VB
    assert isinstance(U, F) and isinstance(V, F)
    assert U > F(1278390497, 10**9) * V
    M, N, R = 8192, 10**10, 32
    C = F(127838, 100000)
    gap = (1 - C) * (1 + F(1, N)) + M * (U - C * V - F(14, 2**R) - 18 * C / N)
    assert gap > F(3, 100)
    return dict(
        target=str(C),
        rounds=M,
        weight_scale=N,
        cutoff=R,
        online_lower_trillionths=int(U * 10**12),
        offline_upper_trillionths=1 + int(V * 10**12),
        ratio_lower_billionths=int(U / V * 10**9),
        normalized_gap_lower_millionths=int(10**6 * gap),
    )


def covers(n):
    total = (1 << n) - 1
    for mask in range(1 << total):
        files = frozenset(i for i in range(1, total + 1) if mask & (1 << (i - 1)))
        union = 0
        for f in files:
            union |= f
        if union == total:
            yield files


def audit():
    weight = (200, 100, 100, 200)
    price = [sum(x for i, x in enumerate(weight) if f & (1 << i)) for f in range(16)]
    tests = 0
    # At C, allow every file of a given maximal size to have been retained.
    for inserted in covers(4):
        if 15 in inserted:
            assert sum(price[f] for f in inserted if f & 8) - 200 >= 400
            continue
        pair = any(f.bit_count() >= 2 for f in inserted)
        two = any((f | g) == 15 for f, g in combinations(inserted, 2))
        light = max(price[f] for f in inserted) <= 300
        pure = 400 if not pair else 328 if (light and not two) else 228
        for k, due in ((3, 228), (2, 328), (1, 400)):
            extra = sum(price[f] for f in inserted if (f & 8 or f.bit_count() > k)) - 200
            assert extra + pure >= due
            tests += 1
    # For a pure-query endpoint, it suffices to inspect the projected
    # intersection of the endpoint files with the insertion cover.
    for last in covers(4):
        if len(last) >= 4:
            continue
        for n in range(len(last) + 1):
            for saved in combinations(last, n):
                if 15 in saved:
                    continue  # insertion-day full file handled above
                W = sum(price[f] for f in last - set(saved))
                for d in (200, 300, 600):
                    bill = W + d * (len(last) - 1)
                    assert bill >= d
                    if all(price[f] <= 300 for f in saved) and all(
                        (f | g) != 15 for f, g in combinations(saved, 2)
                    ):
                        assert bill >= min(600, 2 * d)
                    if all(f.bit_count() == 1 for f in saved):
                        assert bill >= 600
                    tests += 1
    # All B and A covers, including arbitrary overlap and redundancy.
    left, right = list(covers(2)), list(covers(3))
    for old in left:
        for inserted in right:
            extra = sum(price[f] for f in inserted - old) - 100
            pair = any(f.bit_count() >= 2 for f in inserted)
            if 7 in inserted:
                assert extra >= 300
                continue
            if 5 in inserted:
                assert extra >= 200
                continue
            if 3 not in old and pair:
                assert extra >= 100
            if not pair:
                assert 7 not in inserted
            for last in right:
                W = sum(price[f] for f in last - inserted)
                for d, bonus in ((150, 100), (200, 0), (400, 0)):
                    credit = 0 if (7 in last or 5 in last) else bonus
                    bill = W + d * (len(last) - 1) + credit
                    assert bill >= d + bonus
                    if not pair:
                        assert bill >= 400
                    tests += 1
    for inserted in left:
        if 3 in inserted:
            assert sum(price[f] for f in inserted - {1}) >= 300
            continue
        for last in left:
            W = sum(price[f] for f in last - inserted)
            for d, bonus in ((200, 100), (300, 0)):
                assert W + d * (len(last) - 1) + (bonus if 3 not in last else 0) >= 300
                tests += 1
    # Project to X, B, and the delayed C. A is no longer positive.
    for old in left:
        for inserted in right:
            price2 = [
                sum(x for i, x in enumerate((200, 100, 150)) if f & (1 << i)) for f in range(8)
            ]
            extra = sum(price2[f] for f in inserted - old) - 150
            if 7 in inserted:
                assert extra >= 300
                continue
            for last in right:
                W = sum(price2[f] for f in last - inserted)
                for s in (225, 450):
                    bill = W + s * (len(last) - 1)
                    assert bill >= s
                    if 3 not in old and extra < 100:
                        assert bill >= 450
                    tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    report = bounds()
    report["cover_checks"] = audit()
    assert report == json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    print(json.dumps(report, indent=2))
