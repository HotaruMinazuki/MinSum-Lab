"""Three-file policy from research/THREE_SLOTS.md. Only build cost counts."""
from fractions import Fraction as F
from math import ceil
from random import SystemRandom

from .hard_random import Layer, Progress, Shift, exp_below
from .model import amount


def layers(digits=12):
    if type(digits) is not int or digits < 4:
        raise ValueError("use at least four decimal places")
    scale = 10**digits
    def up(x):
        return F(ceil(scale*x), scale)
    l = up(1/(exp_below(F(1), 2*digits+8)-1))
    c = 1+l
    beta = up(1/(exp_below(c, 2*digits+8)-1))
    q = c*beta
    if not F(158, 100) < c < F(159, 100):
        raise ArithmeticError("invalid layer constants")
    return (None, Layer(F(1), F(0), F(0), F(0)), Layer(c, l, l, l),
            Layer(c+q, l+q, beta, q))


def fee(previous, w):
    return 3*previous*w/(3*previous+w) if previous and w else F(0)


class PostReset(Layer):
    """Use the actual probability of skipping the child, including growth."""


class HistoryReset(Layer):
    """The last reset time determines the old mass of a child invocation."""

    def saving(self, prefix, progress, t, z):
        K = prefix[t]
        w = prefix[t+1]-K
        bw = (self.birth-self.growth)*w
        if K*(1-z) <= self.growth*w+bw:
            return bw
        # The solution is below one. At final progress x the expected
        # rebate equals f[0]+sum (f[a]-f[a-1])*min(1,x+past[a]).
        last = max(F(0), bw-K+prefix[1])
        intercept = K*z+self.growth*w+last
        slope = F(0)
        events = []
        for a in range(1, t+1):
            value = max(F(0), bw-K+prefix[a+1]) if a < t else bw
            diff = value-last
            last = value
            if not diff:
                continue
            past = progress[t]-progress[a]
            slope += diff
            intercept += diff*past
            events.append((1-past, diff))
        for edge, diff in events:
            if intercept <= (K-slope)*edge:
                break
            intercept += diff*edge
            slope -= diff
        x = intercept/(K-slope)
        assert z <= x < 1
        return K*(x-z)-self.growth*w


class Refined(Progress):
    def __init__(self, k, lv):
        super().__init__(k, lv)
        self.l = lv[2].birth
        self.post_reset = isinstance(lv[k], PostReset)
        self.history_reset = lv[k] if isinstance(lv[k], HistoryReset) else None
        self.saved = []
        self.allowances = []

    def feed(self, value, audit=None):
        w = F(amount(value))
        t = self.table.append(w)
        W = self.table.mass
        K = W[t]
        z = saved = allowance = F(0)
        if t:
            if K <= 0:
                raise ValueError("fold the initial all-zero prefix first")
            c, beta = self.c, self.beta
            for a in range(t-1, 0, -1):
                g = self.table.pair(self.k-1, a, t)
                y = self.total[t]+z-self.total[a]
                delta = F(0)
                if g > 0 and y < 1:
                    if c*g*(1+beta) >= K*(1-y):
                        delta = 1-y
                    else:
                        delta = c*g*(y+beta)/(K-c*g)
                    z += delta
                if audit is not None:
                    audit(a, t, g, y, delta, K)
            if self.k == 2:
                allowance = self.l * fee(K, w)
            elif self.history_reset is not None:
                saved = self.history_reset.saving(W, self.total, t, z)
                allowance = self.q*w+saved
            elif self.post_reset:
                b = self.c - 1
                den = K-b*w
                extra = 1-z if den <= 0 else min(1-z, (self.q+b*z)*w/den)
                saved = b*w*(z+extra)
                allowance = self.q*w+saved
                assert min(1-z, allowance/K) == extra
            else:
                for s in range(1, t+1):
                    y = min(F(1), self.total[t]+z-self.total[s])
                    mass = W[t]-W[s+1] if s < t else F(0)
                    if self.k == 3:
                        available = self.l*(w-fee(mass, w))
                    else:
                        m = min(1, self.c-1)
                        available = max(0, m*w-mass)
                    saved = max(saved, y*available)
                allowance = self.q*w+saved
            z += min(1-z, allowance/K)
        self.saved.append(saved)
        self.allowances.append(allowance)
        self.total.append(self.total[-1]+z)
        return z


class ThreeSlots:
    def __init__(self, rng=None, digits=12, *, _k=3, _lv=None):
        self.k = _k
        self.lv = layers(digits) if _lv is None else _lv
        self.rng = SystemRandom() if rng is None else rng
        self.shift = Shift(self.rng)
        self.schedule = Refined(self.k, self.lv) if self.k > 1 else None
        self.seen = self.root = 0
        self.started = False
        self.child = None
        self.files = ()

    def emit(self, batch, w):
        if not batch:
            return self.files
        self.seen |= batch
        merge = True
        if self.k > 1 and self.started:
            old = self.schedule.total[-1]
            z = self.schedule.feed(w)
            merge = self.shift.floor(old+z) > self.shift.floor(old)
        elif self.k > 1 and w:
            self.started = True
            self.schedule.feed(w)
        if merge:
            self.root = self.seen
            self.child = None
            self.files = (self.root,)
        else:
            if self.child is None:
                self.child = ThreeSlots(self.rng, _k=self.k-1, _lv=self.lv)
            self.files = (self.root, *self.child.emit(batch, w))
        return self.files

    def step(self, t, batch, cover, weight):
        return self.emit(batch, weight(batch))
