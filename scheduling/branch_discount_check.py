"""Exact arithmetic for the two-branch discount lower bound."""

from fractions import Fraction as F

r = F("1.80141")
x = r - 1
q = 2 * x - 1
a, b, c, d, u, y1 = map(F, (".044601", ".211807", ".365085", ".361436", ".450976", ".255407"))
assert 0 < a < y1 < a + b < d < c < u < 1
N = 12000
cycles = 500000
scale = 10**15


def row(g, w, y, z, T=None):
    A = 1 - z
    assert 0 <= z <= w + y < 1
    F1 = g + y - x * w
    H = g + (1 - x) * w - x * y + 2 * (1 - x) * A
    B = g - x * w
    t = A - y - w - H if T is None else T
    J = H + w + y + t - A
    assert 0 < t < 1 and B + A > F(".27")
    assert H > F(".000002") and J > F(".000002")
    assert B - r * (A + y) + (2 - r) * 100 > 15
    return F1, t, H, J, B + A


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 1 - a - x * a > F(".27")
    G, T, H, J, E = row(-x * a, b, a, a + b, F(".221272"))
    assert b - r * a - q * T < 0
    print("second", *[float(i) for i in (G, T, H, J, E, b - r * a - q * T)])
    for wait in (False, True):
        g = G + (b - r * a - q * T if wait else 0)
        w, y, z = (d, y1, y1) if wait else (c, a + b, a + b + c - d)
        g1, t, h, j, e = row(g, w, y, z, F(".1277365") if wait else F(".1184345"))
        g2 = g1 + w - 3 * x * t - (0 if wait else r * a)
        print("third", wait, *[float(i) for i in (g, t, h, j, e, g1, g2)])
        h = min(g1, g2)
        t0 = F(".187576")
        new, t, s, j, E = row(h, u, d, 0, t0)
        print("fourth", *[float(i) for i in (h, new, t, s, j, E, new - h, h + N * (new - h))])

        assert new - h > F(".000019") and u - 3 * x * t > 0
        assert h + N * (new - h) > F(".03")
    loss = (4 * r + 6) * F(1 + cycles * (3 + N), scale)
    assert cycles * F(".000002") - x - loss > F(".198")
    print("Uniform surplus greater than .198")
