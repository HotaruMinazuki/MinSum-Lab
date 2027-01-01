"""Causal policy for the grouped waits in survival_policy.md.

step() receives only one new positive weight and a mask of keys overwritten
with zero, or no arguments for one query. Key i uses bit 2*i for birth
and bit 2*i+1 for its successor. Files are frozen until replacement.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from secrets import randbits

Y = Q("0.302017135573")
ORDER = 16


@lru_cache(maxsize=16384)
def cdf(j, a):
    if j < 0 or a <= 0:
        raise ValueError("bad elapsed time or weight")
    # Horner evaluation of the partial exponential sum.
    term = Q(1)
    for i in range(ORDER, 0, -1):
        term = 1 + term * j / (a * i)
    return min(Q(1), Y * (2 * term - 1))


def union(files):
    acc = 0
    for mask in files:
        acc |= mask
    return acc


class Draw:
    """A single shared uniform draw. Equality with a threshold has probability zero."""

    def __init__(self, point=None):
        self.point = None if point is None else Q(point)
        if self.point is not None and not 0 <= self.point < 1:
            raise ValueError("point must be in [0,1)")
        self.n = 0
        self.d = 1

    def below(self, p):
        if self.point is not None:
            return self.point < p
        while True:
            if self.n + 1 <= self.d * p:
                return True
            if self.n >= self.d * p:
                return False
            self.n = 2 * self.n + randbits(1)
            self.d *= 2


@dataclass(frozen=True)
class File:
    active: int
    contents: int
    weight: int


class Policy:
    def __init__(self, point=None):
        self.u = Draw(point)
        self.stack = []
        self.births = 0
        self.clock = 0
        self.a = 0
        self.left = 0
        self.bought = False

    def step(self, weight=None, zero=0):
        write = 0
        if weight is not None:
            if not isinstance(weight, int) or weight <= 0:
                raise ValueError("positive integer weight expected")
            new = 1 << (2 * self.births)
            self.births += 1
            retired = []
            while self.stack and self.stack[-1].active & zero:
                retired.append(self.stack.pop())
            if union(f.active for f in retired) != zero:
                raise ValueError("only complete suffix groups may be retired")
            if self.stack and self.stack[-1].weight < weight:
                raise ValueError("weights must be nonincreasing along the stack")
            full = new | (zero << 1) | union(f.contents for f in retired)
            self.stack.append(File(new, full, weight))
            write = weight
            self.clock = 0
        else:
            if zero or not self.stack:
                raise ValueError("expected a pure query after an insertion")
            if self.clock == 0:
                self.a = self.stack[-1].weight
                self.left = len(self.stack) - 1
                while self.left and self.stack[self.left - 1].weight == self.a:
                    self.left -= 1
                self.bought = False
            self.clock += 1
            if not self.bought and self.u.below(cdf(self.clock, self.a)):
                tail = self.stack[self.left :]
                if len(tail) < 2:
                    raise ValueError("expected a trial with at least two equal groups")
                write = len(tail) * self.a
                self.stack[self.left :] = [
                    File(union(f.active for f in tail), union(f.contents for f in tail), write)
                ]
                self.bought = True
            if self.clock == 2 * self.a:
                self.clock = 0
        return tuple(f.contents for f in self.stack), write
