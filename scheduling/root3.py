"""Small exact field Q(sqrt(3)) for the event times in cushion.py."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import total_ordering


def sign(x):
    return (x > 0) - (x < 0)


def pair(a, b):
    return Surd(a, b) if b else a


@total_ordering
@dataclass(frozen=True, slots=True, eq=False)
class Surd:
    a: Q
    b: Q

    def __str__(self):
        return f"{self.a}{'+' if self.b >= 0 else ''}{self.b}*sqrt(3)"

    def __hash__(self):
        return hash((self.a, self.b)) if self.b else hash(self.a)

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, x):
        if isinstance(x, Surd):
            return self.a == x.a and self.b == x.b
        return not self.b and self.a == x

    def __lt__(self, x):
        if isinstance(x, Surd):
            a, b = self.a - x.a, self.b - x.b
        elif isinstance(x, (int, Q)):
            a, b = self.a - x, self.b
        else:
            return NotImplemented
        if not a:
            return b < 0
        if not b or sign(a) == sign(b):
            return a < 0
        return (a < 0) == (a * a > 3 * b * b)

    def __neg__(self):
        return pair(-self.a, -self.b)

    def __add__(self, x):
        if isinstance(x, Surd):
            return pair(self.a + x.a, self.b + x.b)
        if isinstance(x, (int, Q)):
            return pair(self.a + x, self.b)
        return NotImplemented

    __radd__ = __add__

    def __sub__(self, x):
        if isinstance(x, Surd):
            return pair(self.a - x.a, self.b - x.b)
        if isinstance(x, (int, Q)):
            return pair(self.a - x, self.b)
        return NotImplemented

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if isinstance(x, Surd):
            return pair(self.a * x.a + 3 * self.b * x.b, self.a * x.b + self.b * x.a)
        if isinstance(x, (int, Q)):
            return pair(self.a * x, self.b * x)
        return NotImplemented

    __rmul__ = __mul__

    def inverse(self):
        norm = self.a * self.a - 3 * self.b * self.b
        return pair(self.a / norm, -self.b / norm)

    def __truediv__(self, x):
        if isinstance(x, Surd):
            return self * x.inverse()
        if isinstance(x, (int, Q)):
            return pair(self.a / x, self.b / x)
        return NotImplemented

    def __rtruediv__(self, x):
        return self.inverse() * x


ROOT = Surd(Q(0), Q(1))
