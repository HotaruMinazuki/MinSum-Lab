"""Exact rational progress for arbitrary nonnegative weights, cap four."""
from fractions import Fraction as F
from math import ceil

from .hard_random import exp_below
from .three_slots import PostReset, ThreeSlots, layers


def parameters(digits=12):
    if type(digits) is not int or digits < 6:
        raise ValueError("use at least six decimal places")
    lv = layers(digits)
    c = lv[-1].cost
    scale = 10**digits
    q = F(ceil(scale*c/(exp_below(c, 2*digits+8)-1)), scale)
    assert F("1.99") < c < F("1.992")
    return lv+(PostReset(c+q, c+q-1, q/c, q),)


class FourSlots(ThreeSlots):
    def __init__(self, rng=None, digits=12):
        super().__init__(rng, _k=4, _lv=parameters(digits))
