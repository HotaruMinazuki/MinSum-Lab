"""Rational certificate for rolling overwrites in LSM Min-Sum.

All parameters, exponential enclosures, and costs use exact fractions.
No fitted or floating-point value is used in a comparison.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import json

TABLES = {
    "four": ("0.3495", ("0.536", "0.66", "0.65"), ("0.32296", "0.24353", "0.27241")),
    "two": ("0.275", ("0.64",), ("0.3319",)),
    "half": ("0.275", ("0.5",), ("0.30",)),
}

# table, strict lower bound, batch budget including X, round cap, scale and cutoff
CLAIMS = [
    ("four", "1.28", 33, 7, 10**5, 24),
    ("four", "1.285", 112, 10, 10**6, 24),
    ("four", "1.286", 256, 13, 10**6, 24),
    ("four", "1.2865", 850, 17, 2 * 10**6, 24),
    ("four", "1.2867", 60000, 32, 10**8, 32),
    ("two", "1.28", 38, 7, 10**5, 20),
    ("two", "1.285", 200, 13, 10**6, 24),
    ("two", "1.2859", 6000, 20, 2 * 10**6, 24),
    ("half", "1.28", 52, 8, 10**5, 20),
]


@lru_cache(None)
def bounds(x):
    """Taylor polynomials of degrees 19 and 20 enclose exp(-x)."""
    assert isinstance(x, F) and 0 < x < 2
    lo = sum((-x) ** k / factorial(k) for k in range(20))
    hi = lo + x**20 / factorial(20)
    assert isinstance(lo, F) and 0 < lo < hi < 1
    return lo, hi


@lru_cache(None)
def covers(n):
    all_families = []
    for pattern in range(1 << ((1 << n) - 1)):
        files = frozenset(i for i in range(1, 1 << n) if pattern & (1 << (i - 1)))
        mask = 0
        for j in files:
            mask |= j
        if mask == (1 << n) - 1:
            all_families.append(files)
    return all_families


@lru_cache(None)
def projection(w, v, final):
    """Every projected family on insertion day and every query endpoint.

    Bits 1,2,4 are X, the carried key, and the new key. A missing
    pre-existing X,A pair is allowed to appear, but is charged its cost.
    """
    tests = 0
    P = 1 + w + v
    k = (1 + w) / 2
    rates = [(P / 2, False), (P, False)]
    if not final:
        rates.append((k, True))
    price = [(m & 1) + w * bool(m & 2) + v * bool(m & 4) for m in range(8)]
    for pair in (False, True):
        old = {1, 2, 3} if pair else {1, 2}
        for initial in covers(3):
            z = sum(price[x] for x in initial - old) - v
            assert z >= 0
            if 7 in initial:
                assert z >= 1 + w
                tests += 1
                continue
            singles = not pair and all(m in {1, 2, 4} for m in initial)
            if 5 in initial:
                assert z >= 1
            elif not pair and not singles:
                assert z >= w
            for end in covers(3):
                W = sum((price[i] for i in end - initial), F())
                for s, early in rates:
                    bill = W + s * (len(end) - 1)
                    assert bill >= s
                    tip = v if early and not ({5, 7} & end) else F()
                    if 5 not in initial:
                        assert bill + tip >= s + (v if early else F())
                    if singles:
                        assert bill + tip >= P
                    tests += 1
    return tests


def opening(v, alpha):
    a = 1 + v
    assert 0 < alpha < 1 and 0 < v < 1 and v * v + (1 - v) * a == 1
    el, eh = bounds(alpha)
    lo, hi = (1 - v) * (1 + v * el), (1 - v) * (1 + v * eh)
    offline = hi - (1 - v) * a * bounds((1 + v * alpha) / a)[0]
    return v + lo + 1, v + hi + offline, 1 - (1 - v) * eh, 1 - (1 - v) * el


@lru_cache(None)
def link(w, v, beta, cut):
    a = 1 + w
    P = a + v
    k = a / 2
    assert 0 < w < 1 and 0 < v < 1 and 1 <= w + v and k + v >= P / 2 and 1 + v + k >= P
    assert 0 < k * beta < w
    t = v / a
    p = 1 - t
    assert 0 < t < 1 and t * v + p * P == a
    el, eh = bounds(beta)

    def last(e):
        g = (2 * (1 - t * v) / p - P - v * (1 - e)) / P
        assert t * v + p * (P + v * (1 - e) + P * g) / 2 == 1
        assert p * (k + v * e / 2 + P * g / 2) == 1 - v + v * p * e
        return g

    gl, gh = last(el), last(eh)
    assert F(1, 2**cut) < gl <= gh < el
    zl, zh = p * el, p * eh
    ll, lh = 1 - v + v * zl, 1 - v + v * zh
    assert w <= ll

    def truncated(x):
        y = (2 * x + v * beta) / P
        assert beta < y and bounds(y)[0] > gh
        return p * (k + v * eh / 2 - P * bounds(y)[0] / 2)

    return v + ll + 1, v + lh + truncated(w) + truncated(F(1)), 1 - zh, 1 - zl


@lru_cache(None)
def last_link(w, v):
    a = 1 + w
    P = a + v
    p = a / P
    g = (1 - w) / a
    assert 0 < w < 1 and 0 < v < 1 and w + v >= 1
    assert p * P == a and p * P * (1 + g) / 2 == 1 and 0 < g < bounds(2 / P)[0]
    hb = a * (2 - bounds(2 * w / P)[0] - bounds(2 / P)[0]) / 2
    return v + 2, v + 1 + hb, F(), F()


def certify(name, bound, budget, steps, scale, cutoff):
    c = F(bound)
    a, prices, limits = TABLES[name]
    prices = tuple(map(F, prices))
    limits = tuple(map(F, limits))
    assert all((scale * x).denominator == 1 for x in prices)
    assert len(prices) == len(limits) and 2 <= steps < budget
    U = V = volume = F()
    rl = rh = F(1)
    classes = set()
    prev = None
    for i in range(steps):
        w = prices[min(i, len(prices) - 1)]
        if not i:
            row = opening(w, F(a))
        else:
            final = i + 1 == steps
            classes.add((prev, w, final))
            row = (
                last_link(prev, w)
                if final
                else link(prev, w, limits[min(i - 1, len(limits) - 1)], cutoff)
            )
        money, cost, pl, ph = row
        assert all(isinstance(x, F) for x in row) and 0 <= pl <= ph < 1
        U += rl * money
        V += rh * cost
        volume += rh
        rl *= pl
        rh *= ph
        prev = w
    assert not rh and 1 < volume <= steps
    assert max(1 + left + right for left, right, _ in classes) < 3
    # Round lower bound, then the worst case for the expected number of rounds.
    per = 6 * c / scale + F(6, 2**cutoff)
    surplus = U - c * V - volume * per
    gap = (1 - c) * (1 + F(1, scale)) + (budget - steps) * surplus / volume
    assert isinstance(gap, F) and gap > 0 and surplus > 0
    return dict(
        table=name,
        target=bound,
        batches=budget,
        round_cap=steps,
        scale=scale,
        cutoff=cutoff,
        online_1e9=int(U * 10**9),
        offline_1e9=int(V * 10**9) + 1,
        volume_1e9=int(volume * 10**9) + 1,
        normalized_gap_1e9=int(gap * 10**9),
    ), classes


def run():
    results = []
    kinds = set()
    for args in CLAIMS:
        record, classes = certify(*args)
        results.append(record)
        kinds.update(classes)
    checks = sum(projection(*s) for s in kinds)
    return dict(bounds=results, projection_classes=len(kinds), projection_checks=checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    report = run()
    print(json.dumps(report, indent=2))
    assert report == json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
