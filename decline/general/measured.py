"""ABSORB with integer interval observations of absolute error at most 2^-17."""
from fractions import Fraction as Q
from .absorb import AbsorbIntervals, FLOOR

SCALE = 1 << 17
assert Q(2, SCALE) == FLOOR


class MeasuredIntervals(AbsorbIntervals):
    """sample(a,b) returns an integer within one of SCALE times the cost."""

    def advance(self, nonempty, sample):
        def upper(a, b):
            z = sample(a, b)
            if type(z) is not int or z < -1:
                raise ValueError("expected an integer at least -1")
            return Q(max(2, z+1), SCALE)
        return super().advance(nonempty, upper)
