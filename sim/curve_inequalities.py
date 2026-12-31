"""Interval proof for the child curves in research/SIX_SLOTS.md. No floats."""
from fractions import Fraction as F
from math import ceil, floor

from .check_reset import exp_above
from .hard_random import exp_below
from .six_slots import LINES, WINDOW

ZERO = F(0)
ONE = F(1)
SCALE = 10**10


def down(x):
    return F(floor(x*SCALE), SCALE)


def up(x):
    return F(ceil(x*SCALE), SCALE)


def exp_table():
    # Enclose exp(-i/1000). Round out on every multiplication.
    lo = down(1/exp_above(F(1, 1000)))
    hi = up(1/exp_below(F(1, 1000)))
    a = b = ONE
    table = [(a, b)]
    for _ in range(3000):
        a, b = down(a*lo), up(b*hi)
        table.append((a, b))
    return table


EXP = exp_table()


def em(x):
    """For remainder t, 1-t <= exp(-t) <= 1/(1+t)."""
    i = floor(1000*x)
    assert 0 <= i <= 3000
    t = x-F(i, 1000)
    l, h = EXP[i]
    return down(l*(1-t)), up(h/(1+t))


def knots(j, cost):
    if j == 2:
        # Upper envelope by tangents to (cost-1)*3m/(3m+1).
        lines = [(3*(cost-1)/(3*u+1)**2, (cost-1)*(3*u/(3*u+1))**2)
                 for u in map(F, (".2", ".5", 1, 2, 4, 8, 16))]
    else:
        lines = LINES[j]
    all_lines = [(ONE, ZERO), *lines, (ZERO, cost-1)]
    points = []
    for (v, a), (u, b) in zip(all_lines, all_lines[1:]):
        assert v > u and b > a
        ell = (b-a)/(v-u)
        assert not points or points[-1][1] < ell
        points.append((v-u, ell))
    assert sum(rho for rho, _ in points) == 1
    assert sum(rho*t for rho, t in points) == cost-1
    return points


def check_parameters():
    # Layer 2 rounds beta, layer 3 rounds beta, the others round q.
    # The real recurrence and every implementation with >=9 digits fit.
    lo = hi = ONE
    for j in range(2, 7):
        lo, hi = (lo+lo/(exp_above(hi)-1),
                  hi+hi/(exp_below(lo, 26)-1)+max(hi, ONE)/10**9)
        lo, hi = down(lo), up(hi)
        assert WINDOW[j][0] <= lo <= hi <= WINDOW[j][1]
        knots(j, WINDOW[j][0])
        knots(j, WINDOW[j][1])
    assert exp_below(ONE) > F("2.718")


def certify_child(j):
    lo, hi = WINDOW[j-1]
    q = WINDOW[j][0]-hi
    beta_lo, beta_hi = q/hi, (WINDOW[j][1]-lo)/lo
    a = up(beta_hi*exp_above(hi))
    assert q > 0 and (WINDOW[j][1]-lo)*F("2.718") < 1+beta_lo
    pts = knots(j-1, hi)
    own = knots(j, WINDOW[j][1])
    stats = dict(cells=0, max_depth=0)

    def visit(m, M, l, u, depth=0):
        # Monotone upper bound on U. p=1-z and theta=p-eta.
        if l is None:
            p = ONE
            theta = max(ZERO, p-a/(1+F("2.718")*m))
        else:
            D = (min(F(".15"), F("1.4")/m**2) if j == 4
                 else min(F(".232"), F("2.15")/m**2))
            p = min(ONE, a*(1-em(u)[0]))
            theta = max(ZERO, 1+beta_lo-a*em(max(ZERO, l-D)*m/(1+m))[1])
        theta = min(theta, p)
        value = M*(p-theta)
        cutoff = min(M, M*theta/q)
        for rho, t in pts:
            y = min(cutoff, t)
            value += rho*y*(theta-q*y/(2*M))
        if value <= slope*m+intercept:
            stats["cells"] += 1
            stats["max_depth"] = max(stats["max_depth"], depth)
            return
        assert depth < 42, (j, slope, m, M, l, u, value, slope*m+intercept)
        if l is None or (M-m) > M*(u-l):
            mid = (m+M)/2
            visit(m, mid, l, u, depth+1)
            visit(mid, M, l, u, depth+1)
        else:
            mid = (l+u)/2
            visit(m, M, l, mid, depth+1)
            visit(m, M, mid, u, depth+1)

    for i, (slope, intercept) in enumerate(LINES[j]):
        x, y = own[i][1], own[i+1][1]
        visit(x, y, None, None)
        if j >= 4:
            visit(x, y, ZERO, hi)
    return stats


def recheck():
    check_parameters()
    return {str(j): certify_child(j) for j in range(3, 6)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(recheck())
