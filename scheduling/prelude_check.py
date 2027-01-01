"""Rational endpoint checks for the many-arrivals prefix. No LP dependency."""

from fractions import Fraction as Q

PARTS = 10_000
ROUNDS = 10**7
REPEATS = 10**7
DEN = 10**9
SCALE = 10**26
EPS = Q(1, 10**7)
LSM = (
    "1.80409",
    139610266,
    252211035,
    503758705,
    362427104,
    450726474,
    251872621,
    104419994,
    186846423,
)
GENERAL = (
    "1.809832",
    79885726,
    184230462,
    371466452,
    364553665,
    450158137,
    206361279,
    93388386,
    185288198,
    346633396,
    255344762,
    449823151,
    14654807,
    142677080,
    174233838,
)


def verify(table):
    r = Q(table[0])
    a, b, c, d, u, T, t0, tu, *extra = (Q(v, DEN) for v in table[1:])
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    assert 0 < q < 1 and 0 < 3 * x and 0 < 2 - r
    assert 0 < a < b < d < c and d < u and a + b + c < 1
    assert SCALE % (DEN * PARTS) == 0 and 1 - r * a > EPS
    bonus = (PARTS - 1) * a / PARTS
    assert 0 < bonus < T
    values = []

    def row(g, w, y, z, t, credit=0):
        assert 0 < t < 1 and 0 <= z <= y + w < 1
        A = 1 - z
        H = g + P * A + (1 - x) * w - x * y
        J = H + w + y + t - A + credit
        early = g - x * w + A
        stop = g - x * w - r * (A + y) + 100 * (2 - r)
        assert min(H, J, early, stop) > EPS
        values.extend((H, J, early, stop))
        return g + y - x * w

    def worst(g, w, y, z, t, extra_cost):
        F = row(g, w, y, z, t)
        return min(F, F + w - 3 * x * t - r * extra_cost)

    G = row(-x * a, b, a, a + b if extra else 0, T, bonus)
    gd = min(G + b - r * a - q * s + min(s, bonus) for s in (0, bonus, T))
    gi = worst(G, c, a + b, a + b + c - d if extra else 0, t0, a)
    if extra:
        C, Y, f, h, t1, tf = extra
        assert 0 < h < a and a + h < Y < a + b and 0 < C < d < f
        gd = worst(gd, C, Y, Y, t1, 0)
        gd = worst(gd, f, C + h, h, tf, h)
    else:
        assert a < d < a + b
    base = min(gd, gi)
    row(base, u, d, 0, tu)
    inc = d - x * u
    assert u - 3 * x * tu >= 0 and inc > EPS and base + REPEATS * inc > EPS
    values.append(inc)
    count = 1 + ROUNDS * (PARTS + 3 + REPEATS)
    gap = ROUNDS * EPS - x - ((PARTS + 4) * r + 6) * count / SCALE
    assert gap > Q(".19")
    return dict(ratio=str(r), smallest=str(min(values)), gap=str(gap))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for data in LSM, GENERAL:
        print(verify(data))
