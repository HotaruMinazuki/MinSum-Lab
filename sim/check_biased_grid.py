"""Abstract switching stress-test. No dependency on the implementation.

Grid histories are arbitrary nondecreasing pairs of cumulative costs (A,B).
For a B->A switch allow cost A. For an A->B switch allow the previous A
plus the full increment in B. Both relax the price of a partition snapshot.
Four two-dimensional prefix maxima carry all predecessor states. Any strictly
increasing index pair transition is allowed, including jumps over grid values.
"""

from fractions import Fraction as F


def verify(alpha):
    m, n = alpha.numerator, alpha.denominator
    grid = set(range(25))
    for x in (1, n, 2 * n, m, 2 * m):
        for i in range(0, 161, 2):
            for e in (-1, 0, 1):
                grid.add(x * 2**i + e)
    grid = sorted(grid)
    floor = -(1 << 512)
    empty = (floor,) * 4
    prior = [empty] * len(grid)
    for a in grid:
        row = [empty] * len(grid)
        for j, b in enumerate(grid):
            prev = row[j - 1] if j else empty
            aa, bb, ba, ab = (max(x, y) for x, y in zip(prior[j], prev))
            ca = cb = floor
            if a == b == 0:
                cb = 0
            # A is retained if A <= alpha B. B is retained if B <= 2A/alpha.
            if n * a <= m * b:
                ca = max(ca, aa + a)
            else:
                cb = max(cb, ab + b)
            if m * b <= 2 * n * a:
                cb = max(cb, bb + b)
            else:
                ca = max(ca, ba + a)
            total = max(ca, cb)
            assert total >= 0
            assert m * total <= (2 * n + 5 * m) * a
            assert n * total <= (n + 4 * m) * b
            row[j] = (max(aa, ca - a), max(bb, cb - b), max(ba, cb), max(ab, ca - b + a))
        prior = row
    return len(grid) ** 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    values = [F(1), F(5, 8), F(3, 8)] + [F(1, 4 * i * i) for i in (1, 2, 3, 4, 10, 32, 257)]
    print("Alpha choices", len(values), "abstract cost pairs", sum(verify(q) for q in values))
    assert F(8) * sum((F(1, j) for j in range(1, 8)), F(0)) + F(28, 7) < 25
    assert 86 * 10**6 * 64 < 10**13
    assert 8 * 208 * 9 * 2 < 10**6
    print("Scalar bounds passed")
