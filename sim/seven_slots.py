"""Seven-file controller and the growth envelopes used in its subcalls."""

from fractions import Fraction as F
from math import ceil

from .hard_random import exp_below
from .six_slots import Curved, cap as base_cap, parameters as base_parameters
from .three_slots import ThreeSlots


def fine(*vals):
    return tuple((F(a, 10000), F(b, 10000)) for a, b in zip(vals[::2], vals[1::2]))


TIGHT = {
    3: fine(
        7000,
        309,
        6000,
        702,
        5000,
        1196,
        4000,
        1821,
        3000,
        2631,
        2500,
        3131,
        2000,
        3727,
        1500,
        4442,
        1000,
        5361,
        750,
        5949,
        500,
        6672,
        400,
        7025,
        300,
        7440,
        200,
        7943,
        150,
        8254,
        100,
        8628,
        50,
        9138,
        30,
        9415,
    ),
    4: fine(
        7000,
        332,
        6000,
        788,
        5000,
        1419,
        4000,
        2258,
        3000,
        3374,
        2500,
        4079,
        2000,
        4940,
        1500,
        5990,
        1000,
        7386,
        750,
        8149,
        500,
        9023,
        400,
        9533,
        300,
        10135,
        200,
        10874,
        150,
        11348,
        100,
        11893,
    ),
    5: fine(
        7000,
        408,
        6000,
        934,
        5000,
        1682,
        4000,
        2701,
        3000,
        4074,
        2500,
        4972,
        2000,
        6061,
        1500,
        7476,
        1000,
        8999,
        750,
        9910,
        500,
        11252,
        400,
        11916,
        300,
        12680,
    ),
    6: fine(
        7000,
        528,
        6000,
        1152,
        5000,
        2048,
        4000,
        3274,
        3000,
        4914,
        2500,
        5994,
        2000,
        7346,
        1500,
        8854,
        1000,
        10734,
        750,
        12049,
        500,
        13685,
        400,
        14483,
    ),
    7: (),
}


def cap(j, b, mass, w):
    if j == 2:
        return base_cap(j, b, mass, w)
    return min(mass, b * w, *(s * mass + a * w for s, a in TIGHT[j]))


class Tight(Curved):
    charge_limit = staticmethod(cap)


def parameters(digits=12):
    if type(digits) is not int or digits < 12:
        raise ValueError("use at least twelve decimal places")
    layers = base_parameters(digits)
    c = layers[-1].cost
    scale = 10**digits
    q = F(ceil(scale * c / (exp_below(c, 2 * digits + 8) - 1)), scale)
    assert F("2.77565386") <= c <= F("2.77565387")
    assert c + q < F("2.960094")
    return (
        layers[:3]
        + tuple(
            Tight(t.cost, t.birth, t.beta, t.growth, j) for j, t in enumerate(layers[3:], 3)
        )
        + (Tight(c + q, c + q - 1, q / c, q, 7),)
    )


class SevenSlots(ThreeSlots):
    def __init__(self, rng=None, digits=12):
        super().__init__(rng, _k=7, _lv=parameters(digits))
