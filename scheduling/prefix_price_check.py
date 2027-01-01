"""Exact verification for a General prefix with first-write accounting."""

from fractions import Fraction as Q

RATIO = Q("1.81595")
PARTS = 10**6
DEN = 10**9
SCALE = 10**26
ROUNDS = REPEATS = 10**5
EPS = Q(1, 10**5)
START = (258722067, 205510374, 366820773, 449539975, 183639252)
# Kept prefix count k, masses C, h, f, then thresholds t, tau.
PATHS = (
    (234009, 364074571, 2246341, 449477760, 103818000, 181954988),
    (203355, 343448281, 19176911, 448998661, 140306098, 169199236),
)


def verify():
    r, n = RATIO, PARTS
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    a, b, d, u, tu = (Q(v, DEN) for v in START)
    mu = a / n
    m = (n - 1) * mu
    assert SCALE % (DEN * n) == 0
    assert 0 < q < 1 and 0 < x < 1 and 0 < m < a
    assert 0 < a + b < 1 and 1 - r * a > EPS
    assert 0 < d < u and u - 3 * x * tu >= 0
    assert 0 < PATHS[0][2] < PATHS[1][2] < b * DEN
    values = []

    def row(g, w, y, z, t, prefix=False):
        assert 0 < t < 1 and 0 <= z <= y + w < 1
        A = 1 - z
        H = g + (1 - x) * w - x * y + P * A
        J = H + w + y + t - A
        early = g - x * w + A
        stop = g - x * w - r * (A + y) + 100 * (2 - r)
        checks = [early, stop]
        if prefix:
            assert t == mu and A >= m
            checks += [H + m, H + q * (A - mu), J + m]
        else:
            checks += [H, J]
        assert min(checks) > EPS
        values.extend(checks)
        return g + y - x * w

    def continue_row(g, w, y, z, t, cost):
        F = row(g, w, y, z, t)
        return F + min(0, w - 3 * x * t - r * cost)

    G = row(-x * a, b, a, a + b, mu, True)
    inc = d - x * u
    assert inc > EPS
    values.append(inc)
    for j, (k, *raw) in enumerate(PATHS):
        C, h, f, t, tau = (Q(v, DEN) for v in raw)
        assert 0 < k < n and 0 < h < b and 0 < C < d < f
        p = k * mu
        g = G
        if j:
            g += b - r * p + min(0, (n - 1 - q - r * (n - k)) * mu)
        g = continue_row(g, C, b + p, b + p, t, p if not j else 0)
        g = continue_row(g, f, C + h, h, tau, h)
        row(g, u, d, 0, tu)
        assert g + REPEATS * inc > EPS

    count = 1 + ROUNDS * (n + 3 + REPEATS)
    gap = ROUNDS * EPS - x - ((n + 4) * r + 2 * (n + 4)) * count / SCALE
    assert gap > Q(".184")
    return dict(smallest=str(min(values)), gap=str(gap))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
