"""Exact polynomial bounds used in the five-slot proof, all numbers rational."""
from fractions import Fraction as F
from math import ceil, floor

from .check_reset import exp_above
from .hard_random import exp_below

A, C = F("2.306"), F("2.307")
B, D = A-1, C-1
H, LAM = F(".472"), F(".2")
FINE = 10**7


def recheck():
    assert exp_above(C) < F("10.05")
    assert exp_above(D-H) < A
    assert exp_above(F(".693")) < 2
    assert A**2/(2*exp_above(C)) > F(".264")
    assert F(1)/(1/F(".264")+1/F("2.15")) > F(".232")
    assert B*(A-B/2) >= F("2.15")
    assert A/exp_above(D) > F(".5")
    assert F(".232")*(H/A)**2+LAM < F(".221")
    assert C*F(".112") < F(".26")
    assert exp_above(C)*F(".112")/B/exp_below(F(1)) < F(".74")
    assert 1/(exp_below(A)-1) < F(".112")
    stats = dict(cells=0, max_depth=0, intervals=0)
    step = F(1, 500)
    for i in range(ceil(C/step)):
        lower, upper = i*step, (i+1)*step
        d = F(floor(A*FINE/exp_above(C-lower)), FINE)
        high = F(ceil(C*FINE/exp_below(max(F(0), A-upper))), FINE)
        if upper <= d:
            # d*(1+B^2*x/2)*(1+x) >= d*(1-B*x+d*x*(1+B^2*x/2)/2)
            assert d <= 2*B
            continue
        for slope, target in ((0, F(".108")), (LAM, F(".016"))):
            stats["intervals"] += 1
            def certify(lo, hi, depth=0):
                fee = max(0, min(slope, 1-high/A-D*high*hi))
                z = target*lower**2/C**2
                a = upper-B*fee
                t = d*B**2/2
                # P = (1-B*x+(d+t*x)*x/2)*(z-a*x) + x*(1+x)*(d+t*x)
                p = z
                q = z*(d/2-B)-a+d
                r = z*t/2-a*(d/2-B)+d+t
                s = t*(1-a/2)
                def at(x):
                    return p+x*(q+x*(r+x*s)), q+x*(2*r+3*x*s)
                left, g = at(lo)
                right, h = at(hi)
                assert min(left, right) >= 0, (lower, upper, lo, hi, depth, slope)
                if min(3*left+(hi-lo)*g, 3*right-(hi-lo)*h) >= 0:
                    stats["cells"] += 1
                    stats["max_depth"] = max(stats["max_depth"], depth)
                    return
                assert depth < 20, (lower, upper, lo, hi)
                mid = (lo+hi)/2
                certify(lo, mid, depth+1)
                certify(mid, hi, depth+1)
            certify(F(0), 1/B)
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(recheck())
