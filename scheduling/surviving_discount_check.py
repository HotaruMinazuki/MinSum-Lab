"""Two branches with a surviving discounted key. All comparisons are exact."""

from fractions import Fraction as Q


RATIO = Q("1.8015846")
DEN = 10**9
EPS = Q(1, 10**7)
REPEATS = 10**7
SCALE = 10**20
MASSES = (
    45305299,
    211255890,
    365219298,
    350919743,
    251576371,
    450839576,
    361493199,
    450972954,
    8604094,
)
TIMES = (222574066, 117932226, 145927514, 181032492, 187533847)


def verify():
    r = RATIO
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    a, b, c, C, Y, f, d, u, h = (Q(v, DEN) for v in MASSES)
    T, t0, t1, tf, tu = (Q(v, DEN) for v in TIMES)
    assert SCALE % DEN == 0
    assert 0 < h < a and a + h < Y < a + b and 0 < C < d < c < f < u
    assert 0 < q < 3 * x and 1 - a - x * a > EPS
    values = []

    def row(g, w, y, z, t):
        assert 0 < t < 1 and 0 <= z <= y + w < 1
        A = 1 - z
        H = g + P * A + (1 - x) * w - x * y
        J = H + w + y + t - A
        E = g - x * w + A
        stop = g - x * w - r * (A + y) + 100 * (2 - r)
        assert min(H, J, E, stop) > EPS
        values.extend((H, J, E, stop))
        return g + y - x * w

    def worst(g, w, y, z, t, extra):
        F = row(g, w, y, z, t)
        return min(F, F + w - 3 * x * t - r * extra)

    G = row(-x * a, b, a, a + b, T)
    gi = worst(G, c, a + b, a + b + c - d, t0, a)
    gd = worst(G + b - r * a - q * T, C, Y, Y, t1, 0)
    gd = worst(gd, f, C + h, h, tf, h)
    base = min(gi, gd)
    row(base, u, d, 0, tu)
    inc = d - x * u
    assert u - 3 * x * tu >= 0 and inc > EPS and base + REPEATS * inc > EPS
    values.append(inc)
    n = 1 + REPEATS * (4 + REPEATS)
    gap = REPEATS * EPS - x - (4 * r + 6) * n / SCALE
    assert gap > Q(".198")
    return dict(smallest=str(min(values)), gap=str(gap), base=str(base))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
