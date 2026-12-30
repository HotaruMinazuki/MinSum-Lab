"""Exact ratio search and reproducible shrinking. No future is fed to a policy."""
from __future__ import annotations

from collections import OrderedDict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from random import Random

from .exact import opt_cost, optimum
from .model import Decay, KV, Number, amount, ratio, run, unpack


@dataclass(frozen=True)
class Trial:
    xs: tuple
    build: Number
    read: int
    alg: Number
    opt: Number
    ratio: Fraction
    max_components: int


class Evaluator:
    """Create a fresh policy per input. Caching assumes a deterministic policy."""
    def __init__(self, factory, *, k=None, lift=None, cache=4096):
        self.factory, self.k, self.lift = factory, k, lift
        self.cache = OrderedDict()
        self.cap = cache
        self.evaluated = 0
        self.hits = 0

    def __call__(self, xs):
        xs = tuple(tuple(x) if isinstance(x, list) else x for x in xs)
        if xs in self.cache:
            self.hits += 1
            return self.cache[xs]
        a = run(xs, self.factory(), k=self.k, lift=self.lift, keep=False)
        is_dynamic = any(isinstance(x, (KV, Decay)) for batch in xs for x in unpack(batch))
        z = optimum(xs, a.k).cost if is_dynamic else opt_cost(xs, a.k)
        val = Trial(xs, a.build, a.read, a.cost, z, ratio(a.cost, z), a.max_components)
        if val.ratio < 1:
            raise AssertionError(f"candidate beats purported optimum: {val}")
        self.evaluated += 1
        if self.cap:
            self.cache[xs] = val
            if len(self.cache) > self.cap:
                self.cache.popitem(last=False)
        return val


def worst(trials):
    return max(trials, key=lambda z: (z.ratio, -len(z.xs)))


def exhaustive(evaluate, alphabet=(None, 0, 1, 4), max_len=6):
    """Exact argmax over all sequences of lengths 0..max_len inclusive."""
    return worst(evaluate(xs) for n in range(max_len + 1) for xs in product(alphabet, repeat=n))


def stop_early(evaluate, seq):
    """Best stopping prefix for a specified sequence."""
    return worst(evaluate(seq[:n]) for n in range(len(seq) + 1))


def beam(evaluate, alphabet=(None, 0, 1, 3, 8, 64), depth=16, width=24):
    """Adaptive beam including early termination. Finite heuristic, not a bound."""
    if width <= 0 or depth < 0 or not alphabet:
        raise ValueError("nonempty alphabet, width > 0, depth >= 0 required")
    candidates = [evaluate(())]
    best = candidates[0]
    for _ in range(depth):
        children = [evaluate(z.xs + (x,)) for z in candidates for x in alphabet]
        # Keep some low-ratio states with high current cover sizes, as they are
        # vulnerable to a long query tail. All tie-breaking is deterministic.
        children.sort(key=lambda v: v.ratio, reverse=True)
        best = worst([best, children[0]])
        p = max(1, width * 3 // 4)
        candidates = children[:p]
        others = children[p:]
        others.sort(key=lambda v: (v.max_components, v.ratio), reverse=True)
        candidates.extend(others[:width - p])
    return best


def mutate(evaluate, start, alphabet=(None, 0, 1, 2, 4, 16, 64, 256), *,
           seed=783, steps=1000, max_len=48):
    """Seeded insert/delete/reweight/reverse/duplicate hill climb with restarts."""
    rng = Random(seed)
    best = incumbent = evaluate(start)
    for _ in range(steps):
        x = list(incumbent.xs)
        j = rng.randrange(len(x) + 1)
        if not x:
            x.append(rng.choice(alphabet))
        else:
            i = rng.randrange(len(x))
            op = rng.randrange(6)
            if op == 0:
                del x[i]
            elif op == 1:
                x.insert(j, rng.choice(alphabet))
            elif op == 2:
                x[i] = rng.choice(alphabet)
            elif op == 3:
                l, r = sorted((i, j))
                x[l:r] = reversed(x[l:r])
            elif op == 4:
                l, r = sorted((i, j))
                x[j:j] = x[l:r]
            else:
                x[j:j] = [None] * rng.randrange(1, 9)
        cand = evaluate(x[:max_len])
        best = worst((best, cand))
        if cand.ratio >= incumbent.ratio or rng.random() < .08:
            incumbent = cand
        if rng.random() < .04:
            incumbent = best
    return best


def _simpler(x):
    if x is None:
        return
    yield None
    if isinstance(x, (tuple, list)):
        for i in range(len(x)):
            yield tuple(x[:i]) + tuple(x[i+1:])
            for val in _simpler(x[i]):
                if val is not None:
                    yield tuple(x[:i]) + (val,) + tuple(x[i+1:])
    elif isinstance(x, KV):
        for val in sorted({0, 1, x.size // 2}):
            if val < x.size:
                yield KV(x.key, val, x.expires, min(val, x.tombstone), x.deleted, x.value)
    elif isinstance(x, Decay):
        for i in range(len(x.drops)):
            yield Decay(x.size, x.drops[:i] + x.drops[i+1:])
    else:
        z = amount(x)
        for val in sorted({0, 1, z // 2}):
            if val < z:
                yield val


def shrink(xs, predicate):
    """Delta debugging to a fixed point over chunk/single deletions and simplifications.

    The predicate determines the failure condition. This does not guarantee
    globally shortest witnesses. Absolute drop/expiration times remain fixed.
    """
    xs = tuple(xs)
    if not predicate(xs):
        raise ValueError("starting input does not exhibit the requested failure")
    while True:
        start = xs
        width = len(xs)
        while width >= 1:
            i = 0
            while i + width <= len(xs):
                prop = xs[:i] + xs[i + width:]
                if predicate(prop):
                    xs = prop
                else:
                    i += 1
            width //= 2
        for i in range(len(xs)):
            for val in _simpler(xs[i]):
                prop = xs[:i] + (val,) + xs[i + 1:]
                if predicate(prop):
                    xs = prop
                    break
        if xs == start:
            return xs
