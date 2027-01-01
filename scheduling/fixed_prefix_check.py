"""Integer table and exact endpoint verification for fixed additive costs."""

from fractions import Fraction as Q
from itertools import product

RATIO = Q("1.7906")
PARTS = 10_000
DEN = 10**9
H0, G0 = Q("2.34"), Q("4.20")
# All columns are billionths. D, a, b, c and an optional last insertion v.
ROWS = """
74503 190223557 259530844 488073681 2322646875
184902 190151698 259512875 488041994 2322270541
348454 190045253 259486255 487995044 2321713041
590665 189887634 259446829 487925496 2320887466
949180 189654375 259388467 487822516 2319665581
1479438 189309476 259302137 487670123 2317858603
2262822 188800152 259174575 487444804 2315189567
3418230 188049429 258986387 487112096 2311254177
5118132 186945951 258709409 486621752 2305466699
7610072 185330558 258303152 485901123 2296988053
11243751 182979812 257710271 484846427 2284636295
16501545 179588503 256851353 483312095 2266788308
24025188 174756820 255620087 481099471 2241299845
34621973 167994540 253881354 477948564 2205504259
49283314 164749723 253340719 502552728 2183581452
69081799 150888664 249637404 489365747 2110645387
94562228 133432615 244829696 472487719 2017808903
125437668 112897766 238936004 452187124 1906976735
167007313 420078224 332180271 1784206694
228274985 377305902 312494061 1636067545
301242097 317700219 292512058 1447301473
375627641 259662077 271052030 1258747715
440676511 211652766 251188902 1097767864
490588359 176883795 235121272 977193612
525292285 153923724 223463802 895087729
547843663 139592703 215653141 842572087
563137647 294699967 233036396 1065102816
"""


def verify():
    r, n = RATIO, PARTS
    x, q, P = r - 1, 2 * r - 3, 4 - 2 * r
    p2, p3 = 2 - 2 / r, 2 - 3 / r
    assert 0 < q < 1 and 0 < p3 < p2 < 1
    d = Q(0)
    comparisons = []
    bound, least, count = G0, Q(1), 3
    rows = ROWS.strip().splitlines()
    for line in rows:
        D, a, b, c, *tail = (Q(int(v), DEN) for v in line.split())
        assert 0 < D < 1 and D > d
        assert len(tail) <= 1 and all(v > 0 for v in (a, b, c, *tail))
        mu, m = a / n, (n - 1) * a / n
        T = (b - r * a + m) / q
        assert mu <= T and 0 < m < 1
        U = (c - r * a) / (3 * x) if tail else None
        if tail:
            assert U > 0
        # If C is delayed, it alone finances the offline prefix copy.
        # If not, the comparison at B switches at mu.
        for s, t in product((0, mu, T), (0, U) if tail else (0,)):
            extra = b - q * s + (n - 1) * min(s, mu)
            assert extra >= 0
            assert extra - r * min(n * s, a) >= 0
            if t:
                assert c - 3 * x * t >= r * a
                assert extra + c - 3 * x * t - r * a >= 0

        checks = [1 - x * a]
        g, y = -x * a, a
        masses = (b, c, *tail)
        for j, w in enumerate(masses):
            z = w + y
            H = g + (1 - x) * w - x * y + P
            F = g + y - x * w
            checks.append(1 + F)
            credit = m if j == 0 else 0
            checks.append(H + credit + p3 * d * (1 + z))
            if j == 0:
                checks.append(H + q * (1 - mu))
            if j == len(masses) - 1:
                extra = y
            else:
                extra = z + (T if j == 0 else U)
            checks.append(H - 1 + extra + credit + p2 * d * (1 + z))
            g, y = F, z
        assert min(checks) >= D, (D, min(checks) - D)
        comparisons.extend(v - D for v in checks)
        d = D
        count += n + len(masses)
        bound *= 1 + y
        least = min(least, mu, *masses)

    h, g = H0, G0
    starts = (
        1 + h - x * g,
        2 * h - r * (h + p2) + p2 * d * h,
        1 + 2 * g - r * (g + 1 + p2 * (h - 1)) + p2 * d * g,
    )
    assert 1 < h < g and min(starts) > Q(".019")
    assert (r + 2) * (n + 5) * count < Q(".009") * 10 ** (9 * (1 + len(rows)) + 4)
    power = 0
    while 2**power * least < bound:
        power += 1
    assert count <= 270075 and power <= 69 and len(comparisons) == 270
    return dict(
        rows=len(rows),
        inserts=count,
        tests=len(comparisons),
        smallest=str(min(comparisons)),
        start=str(min(starts)),
        spread_exponent=power,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
