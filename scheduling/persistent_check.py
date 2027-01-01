"""Exact certificate for the persistent-key lower bound. No LP dependency."""

from fractions import Fraction as Q


DEN = 10**9
RATIO = Q("1.7925188")
EPS = Q(1, 10**7)
REPEATS = 10**7
SCALE = 10**20

START = (79351681, 295615893, 482086826, 274290870, 274511014, 142945600)
# Rows are surviving mass y, new mass w and the coalescence time limit t.
CHAINS = (
    (
        (358098137, 451847712, 190054151),
        (358067200, 451808675, 190124125),
        (357649229, 451281281, 191069490),
        (352002404, 444156118, 203841477),
        (275713155, 347894365, 376392480),
        (275713155, 347894365, 594653002),
    ),
    (
        (358072172, 451814949, 190112879),
        (357716404, 451366042, 190917554),
        (352909942, 445301250, 201788808),
        (287974098, 363365220, 348660682),
        (287974098, 363365220, 621097207),
    ),
    (
        (357857984, 451544687, 190597329),
        (354822699, 447714766, 197462535),
        (313815661, 395972096, 290212243),
        (313815661, 395972096, 604027904),
    ),
    ((358100660, 451850896, 190048445),),
)


def verify():
    r = RATIO
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    a, b, c, S, T, U = (Q(v, DEN) for v in START)
    assert 0 < a < b < c and 0 < S < T < 1 and 0 < U < 1
    assert 0 < q < 3 * x and 0 < 3 - r and 1 - x * a > EPS
    assert SCALE % DEN == 0
    values = []

    def check(g, y, w, t, prepaid=False):
        assert 0 < y <= w and y + w < 1 and 0 < t < 1
        H = g + (1 - x) * w + P + (P * y if prepaid else -x * y)
        J = H + w + t - 1 + (0 if prepaid else y)
        early = g - x * w + 1
        long_wait = g - x * w - r * (1 + y) + 100 * (2 - r)
        assert min(early, H, J, long_wait) > EPS
        values.extend((early, H, J, long_wait))
        return g + y - x * w

    G = check(-x * a, a, b, T)
    F = check(G, a + b, c, U)
    starts = (
        (F, F - r, c),
        (F + c - r * a - 3 * x * U, F + c - r * a - 3 * x * U + r * (U - 1), c),
        (G + b - r * a - q * T, G + b - r * a - r + (3 - r) * S, a + b),
        (G + b - r * a - q * S, None, a + b),
    )
    count = 0
    for i, (g, h, bound) in enumerate(starts):
        for j, row in enumerate(CHAINS[i]):
            y, w, t = (Q(v, DEN) for v in row)
            assert y <= bound and (i < 2 or y > a)
            bound = y
            repeat = j == len(CHAINS[i]) - 1
            prepaid = repeat and i != 3
            score = h if prepaid else g
            check(score, y, w, t, prepaid)
            gain = y - x * w
            assert score + REPEATS * EPS > EPS
            assert gain > EPS
            values.append(gain)
            if repeat:
                inc = gain + w - (q if prepaid else 3 * x) * t
                assert inc > EPS
                values.append(inc)
            else:
                g += gain + w - 3 * x * t
                h += gain + w - q * t
            count += 1

    n = 1 + REPEATS * (3 + max(map(len, CHAINS)) * REPEATS)
    gap = REPEATS * EPS - x - (4 * r + 6) * n / SCALE
    assert gap > Q(".207")
    return dict(rows=count, smallest=str(min(values)), gap=str(gap))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
