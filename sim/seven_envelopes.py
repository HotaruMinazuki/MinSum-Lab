"""Rational certificate for the sharper layer 3--6 growth envelopes."""

from fractions import Fraction as F
from functools import lru_cache

from .check_reset import exp_above
from .curve_inequalities import ZERO, ONE, down, up, em
from .hard_random import exp_below
from .six_slots import LINES, WINDOW

from .seven_slots import TIGHT


def ranges():
    lo = hi = ONE
    bounds = {}
    for j in range(2, 7):
        lo, hi = (
            lo + lo / (exp_above(hi) - 1),
            hi + hi / (exp_below(lo, 26) - 1) + max(hi, ONE) / 10**9,
        )
        lo, hi = down(lo), up(hi)
        assert WINDOW[j][0] <= lo <= hi <= WINDOW[j][1]
        bounds[j] = (lo, hi)
    return bounds


RANGES = ranges()


def check_top():
    """Separate narrow windows for the real d's and >=12 digit implementations."""
    from math import ceil, floor, factorial

    grid = 10**18
    for rounding in (0, F(1, 10**12)):
        lo = hi = ONE
        for j in range(2, 8):
            lo, hi = (
                lo + lo / (exp_above(hi) - 1),
                hi + hi / (exp_below(lo, 32) - 1) + hi * rounding,
            )
            lo, hi = F(floor(grid * lo), grid), F(ceil(grid * hi), grid)
            if j == 6:
                assert F("2.77565386") < lo <= hi < F("2.77565387")
                assert lo / exp_above(hi) > F(".1729")
                assert lo**2 / exp_above(hi) > F(".48")
                assert exp_above(hi - 1 + F(".343")) < 3 * lo
                beta_upper = 1 / (exp_below(lo, 32) - 1) + rounding
                assert hi * beta_upper < F(".185")
                assert exp_above(hi) * beta_upper < F("1.067")
            if j == 7:
                assert F("2.96009350864") < lo <= hi < F("2.96009350868")
                if not rounding:
                    assert F("2.96009350865") < lo <= hi < F("2.96009350866")
    a = F("2.78")
    assert a**24 / factorial(24) / (1 - a / 25) < F(1, 10**8)
    b = F(5, 7)
    assert 2 * b**61 / (61 * (1 - b * b)) < F(2, 10**8)


def knots(j, cost):
    if j == 2:
        # Supporting tangents include all crossover candidates. Remove inactive lines.
        tangencies = (".2", ".35", ".5", ".7", 1, "1.5", 2, 3, 4, 6, 8, 16, 32)
        candidates = [
            (3 * (cost - 1) / (3 * x + 1) ** 2, (cost - 1) * (3 * x / (3 * x + 1)) ** 2)
            for x in map(F, tangencies)
        ]
    else:
        candidates = TIGHT[j]
    hull = []
    for slope, b in [(ONE, ZERO), *candidates, (ZERO, cost - 1)]:
        lower = ZERO
        while hull:
            a, y, last = hull[-1]
            assert a > slope
            lower = (b - y) / (a - slope)
            if lower > last:
                break
            hull.pop()
        hull.append((slope, b, lower))
    assert hull[0] == (ONE, ZERO, ZERO)
    if j >= 3:
        assert len(hull) == len(candidates) + 2
    result = [(s - t, x) for ((s, _, _), (t, _, x)) in zip(hull, hull[1:])]
    assert sum(r for r, _ in result) == 1 and sum(r * x for r, x in result) == cost - 1
    return result


def logpart(m):
    # m log(1+1/m) by a positive odd series, rounding down after each product.
    y = down(1 / (1 + 2 * m))
    power = y
    total = ZERO
    for j in range(1, 67, 2):
        total += power / j
        power = down(power * y * y)
        if not power:
            break
    return down(2 * m * total)


D = {4: (F(".15"), F("1.4")), 5: (F(".232"), F("2.15")), 6: (F(".23"), F("2.77"))}


def verify(j):
    lo, C = RANGES[j - 1]
    q = RANGES[j][0] - C
    beta = q / C
    a = up((RANGES[j][1] - lo) / lo * exp_above(C))
    gap = a - 1 - beta
    assert 0 <= gap < F(".000005") and a < 2
    assert (RANGES[j][1] - lo) * exp_above(ONE) < 1 + beta
    pts = knots(j - 1, C)
    own = knots(j, RANGES[j][1])
    knots(j, RANGES[j][0])
    if j == 6:
        for s, t in LINES[5]:
            assert any(u <= s and b <= t for u, b in TIGHT[5])
    stats = {"m": 0, "r": 0, "max_m": 0, "max_r": 0}

    def fits(m, limit):
        # Normalized U/m is nonincreasing in m for fixed p and theta.
        lengths = [(r, min(ONE, t / m)) for r, t in pts]

        def cost(p, theta):
            bound = p - theta
            h = theta / q
            for rho, d in lengths:
                t = min(d, h)
                bound += rho * t * (theta - q * t / 2)
            return bound

        x = logpart(m) - (F(".09") if j == 6 else ZERO)
        assert 0 < x < 1
        h0 = a * em(x)[1] / (1 + m)
        if cost(ONE, max(ZERO, 1 - h0)) > limit:
            return False
        if j == 3:
            return True
        d0, d1 = D[j]
        d = min(d0, d1 / m**2)
        scale = m / (1 + m)

        @lru_cache(None)
        def at(t):
            p = a * (1 - em(t + d)[0])
            theta = a * (1 - em(t * scale)[1])
            return cost(p, theta) + gap

        def arc(x, y, depth):
            worst = max(at(x), at(y))
            if worst > limit:
                return False
            if worst + a * (y - x) ** 2 / 8 <= limit:
                stats["r"] += 1
                stats["max_r"] = max(stats["max_r"], depth)
                return True
            assert depth < 32
            mid = (x + y) / 2
            return arc(x, mid, depth + 1) and arc(mid, y, depth + 1)

        return arc(ZERO, C - d, 0)

    def visit(m, M, depth):
        if fits(m, slope + intercept / M):
            stats["m"] += 1
            stats["max_m"] = max(stats["max_m"], depth)
            return
        assert depth < 22, (j, slope, intercept, m, M)
        mid = (m + M) / 2
        visit(m, mid, depth + 1)
        visit(mid, M, depth + 1)

    for i, (slope, intercept) in enumerate(TIGHT[j]):
        visit(own[i][1], own[i + 1][1], 0)
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_top()
    for j in range(3, 7):
        print(j, verify(j), flush=True)
