"""Hard-k recursive random shifts with a causal mass ceiling for each child."""
from dataclasses import dataclass
from fractions import Fraction as Q
from random import SystemRandom

from .hard_entropy import log_interval
from .hard_random import Progress, Shift
from .model import amount, validate_k


@dataclass(frozen=True)
class Level:
    cost: Q
    beta: Q
    growth: Q
    factor: int


def parameters(k, factor=None):
    validate_k(k)
    if k is None:
        raise ValueError("finite capacity required")
    n = k.bit_length()
    b = n.bit_length()
    if factor is None:
        factor = max(2, n//(b**3))
    if type(factor) is not int or factor < 2:
        raise ValueError("need integer F >= 2")
    s = (1+k*n).bit_length()
    B = s*(sum(Q(1, r*2**r) for r in range(1, b+1))+Q(1, (b+1)*2**b))
    C = (1+Q(2, factor))*B+3*factor*factor.bit_length()
    beta, q = Q(1, k*n), Q(1, factor**2)
    levels = [None, Level(C, Q(0), Q(0), factor)]
    for _ in range(2, k+1):
        C *= 1+beta
        levels.append(Level(C, beta, q, factor))
    return tuple(levels)


def competitive_bound(levels):
    k = len(levels)-1
    if k == 1:
        return Q(1)
    p = levels[k]
    rho_upper = 1/log_interval(p.factor)[0]+p.factor*p.growth
    return max(p.cost, 3+2*p.growth)+rho_upper*log_interval(2*k)[1]


def next_threshold(K, ceiling, factor):
    """Least strictly larger grid point. The ceiling itself is a sentinel."""
    K = Q(K)
    if K <= 0:
        raise ValueError("first positive batch must be present")
    if ceiling is None:
        e = K.numerator.bit_length()-K.denominator.bit_length()
        u = Q(2)**e
        return u if u > K else 2*u
    T = Q(ceiling)
    if T <= K or type(factor) is not int or factor < 2:
        raise ValueError("violated ceiling or bad factor")
    # Find largest r >= 0 with K*F^r < T. Never use float logs here.
    lo, hi = 0, 1
    while K*factor**hi < T:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if K*factor**mid < T:
            lo = mid
        else:
            hi = mid
    return T/factor**lo


class BudgetProgress(Progress):
    def __init__(self, k, levels, ceiling):
        super().__init__(k, levels)
        self.ceiling = ceiling
        self.factor = levels[k].factor

    def feed(self, value, audit=None):
        K = self.table.mass[-1]
        w = Q(amount(value))
        if self.ceiling is not None and K+w >= self.ceiling:
            raise ArithmeticError("child received a threshold-crossing batch")
        before = self.total[-1]
        z = super().feed(w, audit)
        if K and K+w >= next_threshold(K, self.ceiling, self.factor):
            self.total[-1] = before+1
            return Q(1)
        return z

    def child_ceiling(self):
        V = self.table.mass[-1]
        return next_threshold(V, self.ceiling, self.factor)-V


class BudgetK:
    """Fixed weights only. Pass a seeded RNG solely for reproducible testing."""
    def __init__(self, k, rng=None, *, factor=None, _levels=None, _ceiling=None):
        self.levels = parameters(k, factor) if _levels is None else _levels
        self.k, self.ceiling = k, _ceiling
        self.rng = SystemRandom() if rng is None else rng
        self.root = self.seen = 0
        self.mass = Q(0)
        self.shift = Shift(self.rng)
        self.progress = BudgetProgress(k, self.levels, _ceiling) if k > 1 else None
        self.child = None
        self.files = ()

    def emit(self, batch, w):
        if not batch:
            return self.files
        self.seen |= batch
        w = Q(amount(w))
        if self.ceiling is not None and self.mass+w >= self.ceiling:
            raise ArithmeticError("strict mass ceiling violated")
        merge = True
        if self.k > 1 and self.mass+w:
            before = self.progress.total[-1]
            z = self.progress.feed(w)
            if self.mass:
                merge = self.shift.floor(before+z) > self.shift.floor(before)
        self.mass += w
        if merge:
            self.root = self.seen
            self.child = None
            self.files = (self.root,)
            if self.k > 1 and self.mass:
                self.limit = self.progress.child_ceiling()
        else:
            if self.child is None:
                self.child = BudgetK(self.k-1, self.rng, _levels=self.levels,
                                     _ceiling=self.limit)
            self.files = (self.root, *self.child.emit(batch, w))
        return self.files

    def step(self, t, batch, cover, weight):
        return self.emit(batch, weight(batch))
