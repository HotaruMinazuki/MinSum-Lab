"""Five positive batch masses and a global insertion bound. Exact checks."""

from fractions import Fraction as Q


RATIO = Q(9, 5)
SCALE = 3_000_000
GOAL = 6000
EPS = Q(44, 10**5)
PARTS = 5
DATA = (1239, 2651, 4950, 3613, 4510, 2576, 1160, 1877)


def verify():
    r, n, L = RATIO, PARTS, SCALE
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    a, b, c, d, u, T, t0, tu = (Q(v, 10**4) for v in DATA)
    m = (n - 1) * a / n
    assert 0 < m < T and 0 < a < d < a + b < c
    assert d < u and 1 - x * a >= EPS
    assert L % (10**4 * n) == L % 3 == 0
    weights = sorted({Q(1, 3), a / n, b, c, u})
    assert len(weights) == 5 and weights[-1] < 20 * weights[0]

    def row(g, w, y, t, credit=0):
        assert 0 < t < 1 and 0 < w + y < 1
        H = g + P + (1 - x) * w - x * y
        J = H + w + y + t - 1 + credit
        early = g + 1 - x * w
        stop = g - x * w - r * (1 + y) + 20 * (2 - r)
        assert min(H, J, early, stop) >= EPS
        return g + y - x * w

    G = row(-x * a, b, a, T, m)
    gd = min(G + b - r * a + min(s, m) - q * s for s in (0, m, T))
    gi = row(G, c, a + b, t0) + min(0, c - 3 * x * t0 - r * a)
    base = min(gd, gi)
    row(base, u, d, tu)
    assert d - x * u >= EPS and u - 3 * x * tu >= 0
    assert base == Q("-.20072")
    count = 3 + (n + 3) * GOAL
    gap = GOAL * EPS + base - 2 - ((n + 4) * r + 6) * count / L
    assert gap > Q(".084")
    return dict(
        positive_batch_weights=[int(w * L) for w in weights], inserts=count, gap=str(gap)
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
