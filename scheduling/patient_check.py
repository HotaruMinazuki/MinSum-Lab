"""Exact certificate combining daily insertions with two offline layouts."""

from fractions import Fraction as Q
from collections import defaultdict

DEN = 10**10
N = 10**6
SCALE = 10**26
CAP = 4 * 10**6
R = Q(1804101, 10**6)
EPS = Q(1, 10**6)
START = (1396617084, 2521719189, 5037754083, 2517596329, 2519120001, 1043909643)
ROWS = """
0 3624271052 4507218883 1868510065
0 3623946844 4506815690 1869237466
0 3619772505 4501624379 1878603116
0 3566025859 4434783713 1999190428
0 2874011529 3574177484 3551810987
0 2874011529 3574177484 5876628955
1 3624073791 4506973565 1868952644
1 3621407017 4503657099 1874935884
1 3587070998 4460955971 1951973030
1 3144977979 3911158099 2943863922
1 3144977979 3911158099 6088841901
2 3622646716 4505198818 1872154466
2 3603032719 4480806364 1916160917
2 3350492932 4166741606 2482765462
2 3350492932 4166741606 5833258394
3 3624300131 4507255047 1868444821
"""


def verify():
    a, b, c, S, T, U = (Q(z, DEN) for z in START)
    r, x, q, P = R, R - 1, 2 * R - 3, 4 - 2 * R
    m = a - a / N
    assert 0 < m < S < T < 1 and 0 < U < 1 and q * S >= m
    assert SCALE % (DEN * N) == 0 and 0 < q < 1
    checks = [1 - x * a]

    def row(g, w, y, t, paid=False, bonus=0):
        assert w >= y > 0 and 0 < t < 1
        H = g + (1 - x) * w + (P * (1 + y) if paid else P - x * y)
        J = H + w + t - 1 + (0 if paid else y) + bonus
        checks.extend([H, J, g + 1 - x * w, g - x * w - r * (1 + y) + 100 * (2 - r)])
        return g + y - x * w

    G = row(-x * a, b, a, T, bonus=m)
    F = row(G, c, a + b, U)
    old = G + b - r * a + m
    base = F + c - r * a - 3 * x * U
    starts = [
        (F, F - r),
        (base, base + r * (U - 1)),
        (old - q * T, old - r + (3 - r) * S),
        (old - q * S, None),
    ]
    table = defaultdict(list)
    for line in ROWS.strip().splitlines():
        j, *triple = map(int, line.split())
        table[j].append(tuple(Q(s, DEN) for s in triple))
    assert [len(table[j]) for j in range(4)] == [6, 5, 4, 1]
    ledgers = []
    for j, (g, h) in enumerate(starts):
        limit = c if j < 2 else a + b
        for i, (y, w, t) in enumerate(table[j]):
            assert 0 < y <= min(limit, w)
            if j >= 2:
                assert y >= a
            limit = y
            last = i == len(table[j]) - 1
            paid = last and j != 3
            used = h if paid else g
            ledgers.append(used)
            row(used, w, y, t, paid=paid)
            D = y - x * w
            checks.append(D)
            if last:
                checks.append(D + w - (q if paid else 3 * x) * t)
            else:
                g += D + w - 3 * x * t
                h += D + w - q * t
    assert min(checks) > EPS and min(ledgers) > -1
    batches = 1 + (N + 2 + 6) * CAP
    gap = CAP * EPS - 1 - x - (N + 6) * (r + 2) * batches / SCALE
    assert gap > 2
    return dict(
        ratio=str(r),
        checks=len(checks),
        minimum=str(min(checks)),
        ledger_floor=str(min(ledgers)),
        batches=batches,
        gap=str(gap),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(verify())
