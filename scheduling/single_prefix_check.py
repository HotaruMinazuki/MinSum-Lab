"""General lower bound with a single fresh record on every insertion day."""

from fractions import Fraction as Q


def verify():
    r = Q("1.81")
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    a, b, d, u, T, U = (Q(v, 10000) for v in (2310, 2211, 3655, 4498, 1083, 1846))
    n, k = 11, 2
    mu, m, p = a / n, (n - 1) * a / n, k * a / n
    L, goal, eps = 10**7, 1300, Q(".001")
    assert L % 10000 == 0 and mu == Q(".021") and 1 - r * a >= eps
    values = []

    def row(g, w, y, z, t, bonus=0):
        assert 0 < t < 1 and 0 <= z <= w + y < 1
        A = 1 - z
        H = g + (1 - x) * w - x * y + P * A
        J = H + w + y + t - A
        values.extend(
            (H + bonus, J + bonus, g - x * w + A, g - x * w - r * (A + y) + 20 * (2 - r))
        )
        if bonus:
            assert A >= bonus
            values.append(H + q * (A - mu))
        return g + y - x * w

    G = row(-x * a, b, a, a + b, mu, m)
    GD = G + b - r * p + min(0, (n - 1 - q - r * (n - k)) * mu)
    F = row(min(G, GD), d, b + p, b + p, T)
    base = F + min(0, d - 3 * x * T - r * p)
    row(base, u, d, 0, U)
    values.append(d - x * u + min(0, u - 3 * x * U))
    assert min(values) >= eps and base >= Q("-.17")
    count = 1 + (n + 3) * goal
    gap = eps * goal + base - x - (r + 2) * (n + 4) * count / L
    assert gap > Q(".21")
    return dict(smallest=str(min(values)), base=str(base), gap=str(gap), inserts=count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
