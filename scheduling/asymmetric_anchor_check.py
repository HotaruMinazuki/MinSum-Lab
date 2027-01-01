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
    w, v, u = F(484, 1000), F(593, 1000), F(1109, 1000)
    a = 1 + w
    P = a + v
    Q = P + u
    d, e = v, F(353, 1000)
    D = d + e
    k = (P - D) / 2
    alpha, beta = F(297, 1000), F(73, 1000)
    t = v / (P - D)
    p = 1 - t
    e1 = 1 - 3 * e / P
    e2 = e1 - 2 * (d - e) / P
    assert 0 < alpha < 1 and 0 < beta < 1 and 0 < t < 1
    assert 2 * k + D == P and k + d > P / 2
    assert t * D + p * P == a and 0 < w < v < 1 and e < w
    assert (1 - w) * a + w * w == 1
    assert 1 + v + k > P and w + v >= P / 2 and k * beta < w
    assert u + w == Q / 2 and a < Q / 2 and 1 + v == Q / 2
    assert w + v >= Q / 3 and P > D and u > 1
    assert Q * D / P <= P and 2 * (a + P) + Q + P * (P + Q) / Q < 14
    assert v - (v - w) >= e and F(2, 3) > v
    LC = P * (F(1, 3) + e1 / 6 + e2 / 2)
    assert LC == P - D and P * (F(2, 3) + e1 / 3) == LC + d
    ea0, ea1 = exp_minus(alpha)
    eb0, eb1 = exp_minus(beta)
    eg0 = 1 - (2 * (w - t * e) / p + (d - e) * (1 - eb0)) / P
    eg1 = 1 - (2 * (w - t * e) / p + (d - e) * (1 - eb1)) / P
    shift = D * beta / 2
    assert beta < 2 * (w + shift) / P
    assert exp_minus(2 * (w + shift) / P)[0] > eg1 >= eg0 > exp_minus(2 * (1 + shift) / P)[1]
    assert exp_minus(3 * v / Q)[0] > e1 > exp_minus(3 / Q)[1]
    assert exp_minus(6 / Q)[0] * e1 > e2**3
    assert min(eg0, e1, e2) > F(1, 2**40)
    LA0, LA1 = (1 - w) * (1 + w * ea0), (1 - w) * (1 + w * ea1)
    LB0 = p * (k + D * eb0 / 2 + P * eg0 / 2)
    LB1 = p * (k + D * eb1 / 2 + P * eg1 / 2)
    assert LB0 > w
    QB0, QB1 = 1 - (1 - w) * ea1, 1 - (1 - w) * ea0
    QC0, QC1 = 1 - p * eb1, 1 - p * eb0
    MA = LA1 - (1 - w) * a * exp_minus((1 + w * alpha) / a)[0]
    MBw = p * (k + D * eb1 / 2 - P * exp_minus(2 * (w + shift) / P)[0] / 2)
    MB1 = LB1 - P * p * root_below(eg0 * exp_minus(2 * (1 + shift) / P)[0], 2)
    MCw = P / 3 * (1 - exp_minus(3 * w / Q)[0])
    MCv = P / 3 * (1 - exp_minus(3 * v / Q)[0])
    MC1 = P * (F(1, 3) + e1 / 6 - root_below(e1 * exp_minus(6 / Q)[0], 3) / 2)
    UB = v + LB0 + 1 + QC0 * (u + 2 * LC)
    VB = v + LB1 + MBw + MB1 + QC1 * (u + LC + MC1 + MCw + MCv)
    U = w + LA0 + 1 + QB0 * UB
    V = w + LA1 + MA + QB1 * VB
    assert isinstance(U, F) and isinstance(V, F)
    assert U > F(1277900536, 10**9) * V
    M, N, R = 262144, 10**11, 40
    C = F(12779, 10000)
    gap = (1 - C) * (1 + F(1, N)) + M * (U - C * V - F(14, 2**R) - 18 * C / N)
    assert gap > F(24, 100)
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
    weight = (1000, 484, 593, 1109)
    price = [sum(x for i, x in enumerate(weight) if f & (1 << i)) for f in range(16)]
    tests = 0
    for inserted in covers(4):
        if 15 in inserted:
            assert sum(price[f] for f in inserted if f & 8) - 1109 >= 2077
            continue
        pair = any(f.bit_count() >= 2 for f in inserted)
        two = any((f | g) == 15 for f, g in combinations(inserted, 2))
        high = max(price[f] for f in inserted)
        if not pair:
            pure = 2077
        elif not two and high <= 1593:
            pure = 1724
        elif not two and high <= 1702:
            pure = 1724 - 109
        else:
            pure = 1131
        for allowed, due in (
            (set(range(1, 8)), 1131),
            ({1, 2, 4, 3, 6}, 1724),
            ({1, 2, 4}, 2077),
        ):
            extra = sum(price[f] for f in inserted - allowed) - 1109
            assert extra + pure >= due
            tests += 1
    for last in covers(4):
        if len(last) >= 4:
            continue
        for n in range(len(last) + 1):
            for saved in combinations(last, n):
                if 15 in saved:
                    continue
                W = sum(price[f] for f in last - set(saved))
                for s in (1062, 1593, 3186):
                    bill = W + s * (len(last) - 1)
                    assert bill >= s
                    if all((f | g) != 15 for f, g in combinations(saved, 2)):
                        for cap in (1593, 1702):
                            if all(price[f] <= cap for f in saved):
                                assert bill >= min(3186, 2 * s) - (cap - 1593)
                    if all(f.bit_count() == 1 for f in saved):
                        if len(last) == 2:
                            assert W >= 2077  # from here use the tail integral
                        else:
                            assert bill >= 3186
                    tests += 1
    left, right = list(covers(2)), list(covers(3))
    for old in left:
        for inserted in right:
            extra = sum(price[f] for f in inserted - old) - 593
            pair = any(f.bit_count() >= 2 for f in inserted)
            if 7 in inserted:
                assert extra >= 1484
                continue
            if 5 in inserted:
                assert extra >= 1000
                continue
            if 3 not in old and pair:
                assert extra >= 484
            for last in right:
                W = sum(price[f] for f in last - inserted)
                for s, bonus in ((1131, 1186), (2077, 0), (4154, 0)):
                    credit = (
                        0
                        if (7 in last or 5 in last)
                        else bonus
                        if any(f.bit_count() >= 2 for f in last)
                        else (1892 if bonus else 0)
                    )
                    bill = 2 * W + s * (len(last) - 1) + credit
                    assert bill >= s + bonus
                    if not pair:
                        assert bill >= 4154
                    tests += 1
    for inserted in left:
        if 3 in inserted:
            assert sum(price[f] for f in inserted - {1}) >= 1484
            continue
        for last in left:
            W = sum(price[f] for f in last - inserted)
            for s, bonus in ((1000, 484), (1484, 0)):
                assert W + s * (len(last) - 1) + (bonus if 3 not in last else 0) >= 1484
                tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    report = bounds()
    report["cover_checks"] = audit()
    assert report == json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    print(json.dumps(report, indent=2))
