"""Exact rational implementation of research/K_UPPER.md (fixed weights).

An invocation draws one shift lazily from independent random bits.
Passing a seeded RNG makes experiments repeatable, not perfectly random.
'None' means a skipped empty batch. A zero is an actual insertion.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil, floor
from random import SystemRandom

from .model import amount, validate_k


@dataclass(frozen=True)
class Layer:
    cost: F
    birth: F
    beta: F
    growth: F

    @property
    def bound(self):
        return max(self.cost, 1+self.birth)


def exp_below(x, terms=24):
    """Positive Taylor terms only. x is nonnegative."""
    y = term = F(1)
    for r in range(1, terms+1):
        term = term*x/r
        y += term
    return y


def parameters(k, digits=9):
    """Index by capacity. Round each increment upward, keeping (8)."""
    validate_k(k)
    if k is None or type(digits) is not int or digits < 0:
        raise ValueError("need a positive capacity and natural precision")
    scale = 10**digits
    def up(x):
        return F(ceil(scale*x), scale)
    lv = [None, Layer(F(1), F(0), F(0), F(0))]
    for _ in range(2, k+1):
        c = lv[-1].cost
        increment = up(c/(exp_below(c)-1))
        beta = increment/c
        q = up((1+beta)/exp_below(F(1)))
        lv.append(Layer(c+increment, lv[-1].birth+q, beta, q))
    return tuple(lv)


class Shift:
    """Resolve floor(progress + uniform) using just enough unbiased bits."""

    def __init__(self, rng):
        self.rng = rng
        self.lo = 0
        self.den = 1

    def floor(self, progress):
        while True:
            low = floor(progress+F(self.lo, self.den))
            high = ceil(progress+F(self.lo+1, self.den))-1
            if low == high:
                return low
            self.lo = 2*self.lo + self.rng.getrandbits(1)
            self.den *= 2


class Table:
    """All E_j(a,b) for a half-open interval, extended one right end at a time."""

    def __init__(self, k):
        self.mass = [F(0)]
        self.cost = [{} for _ in range(k+1)]

    def excess(self, j, a, b):
        if b-a <= j:
            return F(0)
        return self.cost[j][a,b]

    def append(self, value):
        r = len(self.mass)
        self.mass.append(self.mass[-1]+F(amount(value)))
        # Last full merge h (0-based), excess cost is the older mass.
        E, W = self.excess, self.mass
        for j in range(1, min(r, len(self.cost))):
            for a in range(r-j-1, -1, -1):
                if j == 1:
                    self.cost[j][a,r] = E(1,a,r-1)+W[r-1]-W[a]
                else:
                    self.cost[j][a,r] = min(
                        E(j,a,h)+W[h]-W[a]+E(j-1,h+1,r)
                        for h in range(a,r))
        return r-1

    def pair(self, j, a, t):
        E = self.excess
        g = E(j,a,t+1)-E(j,a+1,t+1)-E(j,a,t)+E(j,a+1,t)
        if g < 0:
            raise ArithmeticError("negative mixed difference")
        return g


class Progress:
    """One deterministic fractional schedule, independent of all rounding."""

    def __init__(self, k, lv):
        self.k = k
        self.table = Table(k-1)
        self.total = [F(0)]
        self.c, self.beta, self.q = lv[k-1].cost, lv[k].beta, lv[k].growth

    def feed(self, value, audit=None):
        w = F(amount(value))
        t = self.table.append(w)
        K = self.table.mass[t]
        z = F(0)
        if t:
            if K <= 0:
                raise ValueError("fold the initial zero-weight prefix first")
            c, beta = self.c, self.beta
            for a in range(1,t):
                g = self.table.pair(self.k-1,a,t)
                y = self.total[t]+z-self.total[a]
                delta = F(0)
                if g > 0 and y < 1:
                    if c*g*(1+beta) >= K*(1-y):
                        delta = 1-y
                    else:
                        delta = c*g*(y+beta)/(K-c*g)
                    z += delta
                if audit is not None:
                    audit(a,t,g,y,delta,K)
            z += min(1-z, self.q*w/K)
        self.total.append(self.total[-1]+z)
        return z


class RandomK:
    """Online hard-k build-cost policy. No assumption about the stream length."""

    def __init__(self, k, rng=None, *, layers=None):
        if layers is None:
            layers = parameters(k)
        self.k, self.layers = k, layers
        self.rng = SystemRandom() if rng is None else rng
        self.root = self.seen = 0
        self.started = False
        self.shift = Shift(self.rng)
        self.progress = Progress(k, layers) if k > 1 else None
        self.child = None
        self.files = ()

    def emit(self, batch, w):
        if not batch:
            return self.files
        self.seen |= batch
        merge = True
        if self.k > 1:
            if self.started:
                before = self.progress.total[-1]
                z = self.progress.feed(w)
                merge = self.shift.floor(before+z) > self.shift.floor(before)
            elif w:
                self.started = True
                self.progress.feed(w)
        if merge:
            self.root = self.seen
            self.child = None
            self.files = (self.root,)
        else:
            if self.child is None:
                self.child = RandomK(self.k-1, self.rng, layers=self.layers)
            self.files = (self.root, *self.child.emit(batch,w))
        return self.files

    def step(self, t, batch, cover, weight):
        return self.emit(batch, weight(batch))
