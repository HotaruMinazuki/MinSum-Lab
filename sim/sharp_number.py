"""Exact arithmetic at the positive root used in THREE_EQUAL.md.

A number is a polynomial of degree at most three with rational coefficients.
Sign tests use rational enclosures, never a floating-point tolerance.
"""
from fractions import Fraction as Q
from functools import lru_cache, total_ordering


def polynomial(x):
    return (((117*x-334)*x+179)*x+174)*x-141


LO = Q(16481012852574565261775247069, 10**28)
HI = LO + Q(1, 10**28)
assert polynomial(LO) < 0 < polynomial(HI)


@lru_cache(None)
def sign(c):
    if not any(c[1:]):
        return (c[0] > 0) - (c[0] < 0)
    a, b = LO, HI
    while True:
        bottom = sum(v*(a if v >= 0 else b)**i for i, v in enumerate(c))
        top = sum(v*(b if v >= 0 else a)**i for i, v in enumerate(c))
        if bottom > 0:
            return 1
        if top < 0:
            return -1
        mid = (a+b)/2
        if polynomial(mid) < 0:
            a = mid
        else:
            b = mid


@lru_cache(maxsize=16384)
def times(a, b):
    p = [Q(0)]*7
    for i, u in enumerate(a):
        if not u:
            continue
        for j, v in enumerate(b):
            if v:
                p[i+j] += u*v
    for i in range(6, 3, -1):
        if p[i]:
            for j, value in enumerate((141, -174, -179, 334)):
                p[i-4+j] += p[i]*Q(value,117)
    return tuple(p[:4])


def linear(rows):
    """Solve an augmented square nonsingular system by elimination."""
    a = [list(row) for row in rows]
    n = len(a)
    assert all(len(row) == n+1 for row in a)
    for i in range(n):
        pivot = next(j for j in range(i,n) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        u = a[i][i]
        a[i] = [v/u for v in a[i]]
        for j in range(n):
            if i != j and a[j][i]:
                c = a[j][i]
                a[j] = [v-c*w for v,w in zip(a[j],a[i])]
    return [row[-1] for row in a]


@lru_cache(None)
def inverse(c):
    if not any(c[1:]):
        return (1/c[0], Q(0), Q(0), Q(0))
    cols = [times(c, tuple(Q(i == j) for j in range(4))) for i in range(4)]
    out = tuple(linear([(*row,Q(i == 0)) for i,row in enumerate(zip(*cols))]))
    assert times(c,out) == (1,0,0,0)
    return out


def value(n):
    if isinstance(n, Exact):
        return n.c
    if not isinstance(n, (Q,int)):
        raise TypeError("exact coefficients required")
    return (Q(n), Q(0), Q(0), Q(0))


@total_ordering
class Exact:
    def __init__(self, coeff):
        self.c = coeff if isinstance(coeff,tuple) else value(coeff)

    def __bool__(self):
        return any(self.c)

    def __eq__(self, other):
        if not isinstance(other,(Exact,Q,int)):
            return NotImplemented
        return self.c == value(other)

    def __lt__(self, other):
        return sign((self-other).c) < 0

    def __neg__(self):
        return Exact(tuple(-x for x in self.c))

    def __add__(self, other):
        return Exact(tuple(x+y for x,y in zip(self.c,value(other))))

    __radd__ = __add__

    def __sub__(self, other):
        return Exact(tuple(x-y for x,y in zip(self.c,value(other))))

    def __rsub__(self, other):
        return (-self)+other

    def __mul__(self, other):
        return Exact(times(self.c, value(other)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        return Exact(times(self.c, inverse(value(other))))

    def __rtruediv__(self, other):
        return Exact(times(value(other), inverse(self.c)))

    def __repr__(self):
        return 'Exact' + str(self.c)


R = Exact(tuple(map(Q, (0,1,0,0))))
assert polynomial(R) == 0
