"""Rational parameters for the hard-capacity entropy bound.

The unmodified Progress and RandomK implement the online actions. Use
competitive_bound for this analysis. Layer.bound retains its older meaning.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil

from .hard_random import Layer, RandomK, exp_below
from .model import validate_k


def _capacity(k):
    validate_k(k)
    if k is None:
        raise ValueError("finite capacity required")


def asymptotic_start(k):
    """C_1, beta, q from section 4, with no large table or float."""
    _capacity(k)
    n = k.bit_length()
    b = n.bit_length()
    L = 1+(b-1)//2
    s = (1+k*n).bit_length()
    log2_up = sum(F(1, (2**r)*r) for r in range(1, b+1))+F(1, (2**b)*(b+1))
    return s*log2_up+L*F(11, 4)**(L-1), F(1, k*n), F(1, L)


def parameters(k, *, finite=False):
    """Return layers for target k. Recompute when the target changes."""
    c, beta, q = asymptotic_start(k)
    if finite:
        c, q = F(2), F(1, 2)
    out = [None, Layer(c, F(0), F(0), F(0))]
    for j in range(2, k+1):
        if finite:
            step = F(ceil(10**9*c/(exp_below(c)-1)), 10**9)
            beta = step/c
        c *= 1+beta
        out.append(Layer(c, (j-1)*q, beta, q))
    return tuple(out)


def policy(k, rng=None, *, finite=False):
    return RandomK(k, rng, layers=parameters(k, finite=finite))


@lru_cache(None)
def coefficient_upper(q):
    """Rational upper bound on 1/I(q). The hand proof takes the exact limit."""
    if not 0 < q <= 1:
        raise ValueError("need q in (0,1]")
    if q == F(1, 2):
        return F(2, 3)
    x = 1/exp_below(1/F(q))
    return 1/(F(314159, 100000)**2/6-x-x*x/(4*(1-x)))


@lru_cache(4096)
def log_interval(x):
    """Enclose ln(x), x >= 1. Reduce to [1,2] and use the atanh series."""
    x = F(x)
    if x < 1:
        raise ValueError("need x >= 1")
    def unit(y):
        v = (y-1)/(y+1)
        t = v
        s = F(0)
        for j in range(1, 26, 2):
            s += 2*t/j
            t *= v*v
        return s, s+2*t/(27*(1-v*v))
    power = x.numerator.bit_length()-x.denominator.bit_length()
    power -= int(x < (1 << power))
    y = x/(1 << power)
    a, b = unit(F(2))
    l, h = unit(y)
    return power*a+l, power*b+h


def competitive_bound(layers):
    """Upper bound from (7) at a = 2k, for layers constructed above."""
    k = len(layers)-1
    if k == 1:
        return F(1)
    lam = coefficient_upper(layers[k].growth)
    return max(layers[k].cost, 1+lam)+lam*log_interval(2*k)[1]
