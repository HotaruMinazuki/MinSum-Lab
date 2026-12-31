"""All weights, five slots. See research/FIVE_SLOTS.md."""
from fractions import Fraction as F
from math import ceil

from .four_slots import parameters as four_parameters
from .hard_random import exp_below
from .three_slots import HistoryReset, ThreeSlots


def parameters(digits=12):
    lv = four_parameters(digits)
    c = lv[-1].cost
    scale = 10**digits
    q = F(ceil(scale*c/(exp_below(c, 2*digits+8)-1)), scale)
    assert F("2.306") < c < F("2.307") and q/c < F(".112")
    return lv+(HistoryReset(c+q, c+q-1, q/c, q),)


class FiveSlots(ThreeSlots):
    def __init__(self, rng=None, digits=12):
        super().__init__(rng, _k=5, _lv=parameters(digits))
