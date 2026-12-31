"""Rational certificate for the two loss regimes of research/SIX_SLOTS.md."""
from fractions import Fraction as F
from functools import lru_cache

from .check_reset import exp_above
from .curve_inequalities import ONE, ZERO, em, knots
from .hard_random import exp_below
from .six_slots import WINDOW

A, C = WINDOW[5]
B = A-1
H, GAMMA = F(".621"), F(".072")
CUT, CREDIT = F(".61"), F(".23")
EARLY, LATE = F(".00042"), F(".0004")
LOW = F(".014"), tuple(map(F, (".042", ".051", ".060", ".070")))
HIGH = F(".030"), tuple(map(F, (".035", ".042", ".050", ".0595")))
BEFORE, AFTER = F(".134"), F(".090")


def constants():
    assert exp_above(C-1-H) < A
    assert exp_above(H+GAMMA) < 2 and exp_above(H+BEFORE) < 3
    assert A/exp_above(C-1) > F(".5")
    assert A**2/(2*exp_above(C)) > F(".252") and (A**2-1)/2 >= F("2.77")
    assert 1/(1/F(".252")+1/F("2.77")) >= CREDIT
    qhi = WINDOW[6][1]-A
    assert qhi < F(".22")
    assert qhi/A*exp_above(C)*(exp_above(BEFORE/B)-1+1/(B*exp_below(ONE))) < F(".62")
    assert LOW[0]*4+CREDIT*(H/A)**2 <= GAMMA
    assert HIGH[0]*4+CREDIT*(H/A)**2 <= BEFORE
    assert HIGH[0]*3 <= AFTER and HIGH[0]*2 <= GAMMA
    assert sum(LOW[1]) <= CREDIT
    assert sum(HIGH[1])+5*EARLY*(C/CUT)**2+4*LATE <= CREDIT


def recheck():
    constants()
    low, high = knots(5, A), knots(5, C)
    pts = []
    for (p, s), (w, t) in zip(low, high):
        assert w == p and s <= t
        pts.append((p, s, t))
    endpoints = [(ZERO, ZERO)]+[(s, t) for _, s, t in pts]
    stats = dict(cells=0, max_depth=0)

    @lru_cache(None)
    def params(l, u):
        # d = c exp(r-c), uniformly over the whole rectangle.
        return A*em(C-l)[0], C*em(max(ZERO, A-u))[1], (l/C)**2

    def visit(l, u, p, t, tests, depth=0):
        d, D, scale = params(l, u)
        weights = []
        base = d
        for rho, ell, top in pts:
            length = min(ell, 1/t)
            base += d*rho*p*length**2/2
            h = max(ZERO, 1-D/A-D*min(ONE, top*t))
            weights.append((rho*h, length))
        bounds = {}
        failed = []
        for h, lam, mu, penalty, limit, normalized in tests:
            if h not in bounds:
                short, long = endpoints[h]
                bonus = sum(w*max(ZERO, length-long) for w, length in weights)
                bounds[h] = base+bonus, min(short, 1/t)
            f, m = bounds[h]
            z = limit*scale if normalized else limit
            a = u+mu-lam*m-penalty*d
            # P=(z-ax)(1-Bx+fx/2)+(1+x)fx.
            v = f/2-B
            g, b = z*v-a+f, f-a*v
            # The three Bernstein coefficients on [p,t].
            if min(z+p*(g+b*p), z+t*(g+b*t), z+(p+t)*g/2+p*t*b) < 0:
                failed.append((h, lam, mu, penalty, limit, normalized))
        stats["cells"] += len(tests)-len(failed)
        stats["max_depth"] = max(stats["max_depth"], depth)
        if not failed:
            return
        assert depth < 46, (l, u, p, t, failed)
        if u-l > 4*(t-p):
            mid = (l+u)/2
            visit(l, mid, p, t, failed, depth+1)
            visit(mid, u, p, t, failed, depth+1)
        else:
            mid = (p+t)/2
            visit(l, u, p, mid, failed, depth+1)
            visit(l, u, mid, t, failed, depth+1)

    for (lam, limits), maximum in ((LOW, CUT), (HIGH, C)):
        tests = [(h, lam, j*lam, ZERO, z, True)
                 for j, z in enumerate(limits) for h in range(len(endpoints))]
        visit(ZERO, maximum, ZERO, 1/B, tests)
    # The last knot nullifies the entire positive-part bonus.
    h = len(pts)
    visit(ZERO, C, ZERO, 1/B, [(h, ZERO, BEFORE, ONE, EARLY, False),
                              (h, ZERO, AFTER, ONE, LATE, True)])
    stats["r_intervals"] = params.cache_info().currsize
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(recheck())
