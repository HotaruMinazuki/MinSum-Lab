"""Exact offline optima for every prefix of the eleven long scan fixtures.

The proof of the formula, including split and overlapping input, is in scan_opt.md.
All amounts and comparisons below are exact. No optimization library is needed.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
import json
from pathlib import Path

from check_paired import as_batches, score, cover_dp
from check_three_scans import fixtures, hard
from dual_owner import run as two
from three_scans import run as three
from check_reclaim import renewal
from reclaim import run as refund
from joint_seed import run as joint
from pledge import run as pledge
from sidepay import run as sidepay
from recall import run as recall
from couple import run as couple


def families():
    yield from fixtures()
    yield "double_delay", renewal(more=21)
    yield "refund_forward", renewal(survivor=Q(17, 5), portion=4)
    yield "middle", hard("middle", 55, Q(53, 100), Q(1, 100))
    yield "repeat", hard("kept", 31, Q(9, 10), Q(1, 80))


def shape(rows):
    n = next(i for i, row in enumerate(rows) if len(row) != 2 * (i + 1)) - 1
    T, s, f = n + 10, n + 11, n + 37
    if n == 0:
        assert rows == [
            (10, 27) if t < T else (10, 27, Q(283, 7)) if t == T else (0, 0, Q(283, 7))
            for t in range(57)
        ]
        return n, False
    assert n >= 10 and f < len(rows) <= s + 47
    cancel = len(rows[f]) > len(rows[f - 1])
    young, h = rows[s], rows[T][-1]
    assert h >= len(rows) - T
    for i in range(n):
        assert rows[i][2 * i] >= s - i + 24
        assert young[2 * i] == 0 and 0 < young[2 * i + 1]
        assert rows[i][2 * i + 1] == young[2 * i + 1]
    charges = sorted((sum(young[2 * i : 2 * i + 2]) for i in range(n + 1)), reverse=True)
    assert charges[0] <= Q("10.1") and sum(charges[:2]) <= Q("11.2")
    assert rows[n][-2] == 10 and rows[n][-1] >= 27
    assert young[-3:-1] in ((0, 0), (10, Q(".1")))
    for t, row in enumerate(rows):
        count = min(t + 1, n + 1)
        if t < s:
            assert row[: 2 * count] == rows[n][: 2 * count]
        elif t < f or cancel:
            assert row[: 2 * count] == young[: 2 * count]
        else:
            assert all(0 <= row[j] <= rows[t - 1][j] for j in range(2 * count))
        assert row[2 * count :] == ((h,) if t >= T else ()) + (
            (40,) if cancel and t >= f else ()
        )
    return n, cancel


def optimal(rows, n, cancel, N):
    """Return the proved lower bound and a physical cover attaining it."""
    T, s, f = n + 10, n + 11, n + 37
    H = 1 << (2 * n + 2)
    original = tuple(3 << (2 * i) for i in range(n + 1))
    path = [original[: min(t + 1, n + 1)] for t in range(min(N, T))]
    if not n:
        u = max(0, N - T)
        opt = 37 + min(T, N) + (Q(283, 7) if u else 0) + u + min(u, 37)
        path.extend([((7,) if u >= 37 else (3, 4))] * u)
        return opt, path
    old = sum(sum(rows[i][2 * i : 2 * i + 2]) + min(s, N) - i for i in range(min(n + 1, N)))
    base = old + (rows[T][-1] + N - T if N > T else 0)
    if N <= T:
        return base, path
    D = N - s
    charges = [sum(rows[s][2 * i : 2 * i + 2]) for i in range(n + 1)]
    if not cancel or N <= f:
        path.append(original + (H,))
        partial = D + sum(min(D, x) for x in charges)
        stay = len(original) * D
        post = original
        if partial < stay:
            keep = tuple(mask for mask, x in zip(original, charges) if x >= D)
            post = keep + (sum(original) - sum(keep),)
        path.extend([post + (H,)] * D)
        return base + min(stay, partial), path
    # The T column takes light records while their own birth columns
    # are still needed. The first new batch at f takes the residuals.
    light = sum(2 << (2 * i) for i in range(n))
    if rows[s][2 * n]:
        light |= 1 << (2 * n)
    residual = sum(original) - light
    path.append(original + (H | light,))
    path.extend([(residual, H | light)] * (f - s))
    path.extend([(H | light, (H << 1) | residual)] * (N - f))
    price = 40 + N - f
    return base + price + f - s + sum(charges) + rows[s][2 * n + 1], path


def audit():
    out = {}
    for name, rows in families():
        n, cancel = shape(rows)
        xs = as_batches(rows, False)
        candidates = [
            alg(rows)[1] for alg in (two, three, refund, joint, pledge, sidepay, recall, couple)
        ]
        cert = []
        for N in range(1, len(rows) + 1):
            opt, witness = optimal(rows, n, cancel, N)
            assert len(witness) == N and score(xs[:N], witness).cost == opt
            if n == 0:
                assert opt == cover_dp(xs[:N]).cost
            costs = [score(xs[:N], path[:N]).cost for path in candidates]
            assert opt <= costs[0] <= Q(47, 14) * opt
            assert opt <= costs[1] <= Q(67, 20) * opt
            assert opt <= costs[2] <= Q(133, 40) * opt
            assert opt <= costs[3] <= Q(83, 25) * opt
            assert opt <= costs[4] <= Q(33, 10) * opt
            assert opt <= costs[5] <= Q(82, 25) * opt
            assert opt <= costs[6] <= Q(3271, 1000) * opt
            assert opt <= costs[7] <= Q(327, 100) * opt
            cert.append((opt, *costs))
        out[name] = dict(
            prefixes=len(cert),
            records=len(rows[-1]),
            finish=[str(x) for x in cert[-1]],
            worst=[str(max(Q(t[j], t[0]) for t in cert)) for j in (1, 2, 3, 4, 5, 6, 7, 8)],
        )
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    p = ArgumentParser()
    p.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("scan_opt.json")
    if p.parse_args().save:
        path.write_text(
            json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print("prefixes", sum(t["prefixes"] for t in data.values()))
    for i in range(8):
        print(max((Q(t["worst"][i]), name) for name, t in data.items()))
