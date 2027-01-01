"""Exact prefix, unrestricted offline and LSM replay checks for couple.py."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from check_paired import as_batches, score, cover_dp
from check_relay import histories
from couple import (
    Couple,
    File,
    Unit,
    Wallet,
    CoupleLSM,
    SIGMA,
    BETA,
    KAPPA,
    LAMBDA,
    ETA,
    MU,
    HEDGE,
    ALPHA,
    MARGIN,
    GAMMA,
    RMAX,
    TMAX,
    UMAX,
    SLOPE,
    run,
)
from sim import KV, frames, verify_kv_reads


def trialrows(mode="alive", d=23, part=Q(6, 5), n=20, p=10, shift=Q(0), v=None):
    if v is None:
        v = (d - HEDGE * p) / KAPPA
    f = p + d
    out = []
    for step in range(int(f) + 22):
        row = [p if step <= p else 0, d if step <= p else 0]
        if step >= p:
            row.append(d + v)
        for j in range(min(step - p, n)):
            row.extend(
                [
                    f - (p + 1 + j) - shift if step < f - 1 else 0,
                    part + shift + Q(n - j, 10000) if step < f or mode != "loss" else 0,
                ]
            )
        if mode == "cancel" and step >= f:
            row.append(70)
        out.append(tuple(row))
    return out


def collision(end=103, lost=False):
    return [(94,), (94, 2), (94, 2, 110)] + [(0 if lost else 94, 2, 110)] * (end - 3)


def guard_forward():
    return [(13,)] * 12 + [(13, 100)] + [(13, 0)] * 83


def hold_debt():
    return [(13, 73)] + [(13, 73, 13)] * 12 + [(0, 73, 13, 100)] * 80


def guard(mode):
    original = (2, 100)
    suffix = (2, 100, 130) if mode == "take" else (2, 0) if mode == "lost" else original
    return [(2,), original] + [suffix] * 100


class Affine(tuple):
    def __add__(self, rhs):
        return Affine(left + right for left, right in zip(self, rhs, strict=True))

    def __sub__(self, rhs):
        return self + (-1) * rhs

    def __rmul__(self, num):
        return Affine(num * v for v in self)

    def __truediv__(self, den):
        return (1 / Q(den)) * self


def certify(rows, goal, support):
    # Choose the unique linear combination with the same nonconstant terms.
    n = len(support)
    table = [[rows[j - 1][k] for j in support] + [goal[k]] for k in range(1, len(goal))]
    for i in range(n):
        pivot = next(j for j in range(i, len(table)) if table[j][i])
        table[i], table[pivot] = table[pivot], table[i]
        table[i] = [v / table[i][i] for v in table[i]]
        for j in range(len(table)):
            if j != i:
                table[j] = [u - table[j][i] * v for u, v in zip(table[j], table[i])]
    residual = goal
    for i, j in enumerate(support):
        factor = table[i][-1]
        assert isinstance(factor, Q) and factor > 0
        residual = residual - factor * rows[j - 1]
    assert all(v == 0 for v in residual[1:]) and residual[0] > 0
    return residual[0]


def constants():
    s, b, k, lam, e, mu, h = SIGMA, BETA, KAPPA, LAMBDA, ETA, MU, HEDGE
    a, m, g = ALPHA, MARGIN, GAMMA
    assert k == 1 - b and lam == 1 + b and e == 1 + s and mu == s + b and h == e - b
    assert a == mu * k / lam and m == 1 - mu * h and g == e - m
    assert m > s > b and 0 < b < mu * k
    assert h * (k - b / h) > 1 - s
    lower = k - b / h
    assert lower > Q(1, 2) and mu * lower > b
    assert 3 * b / h + b / (s * h) <= e * (1 - b - b / h) and h > 1 and b * (1 + h) < 1
    eps = b / h - b * lower
    F = SLOPE
    R = RMAX

    assert TMAX == m / a - e and UMAX == F * TMAX / (1 - F) < s
    assert h - UMAX > b * RMAX / lam
    assert g / s > 1 + mu
    assert 1 < e - UMAX and 0 < a < F < 1 and m > a * lam
    assert h - 1 + mu * h >= (1 + mu) * s and 2 * b * mu < k * k
    assert F * R > m > s and g > 0 and 0 < eps < s * k
    x1 = g * (k - eps / s) / (1 - a)
    y1 = (g / s - 1 - mu) / (1 - a)
    x2 = R * (k - eps / s)
    y2 = R / s - (1 + mu) / (F - a)
    cut = (x2 - x1) / (y1 - y2)
    cut = max(Q(0), min(eps, cut))
    for val in (Q(0), cut, eps):
        lower = max(x1 + y1 * val, x2 + y2 * val)
        assert F * (R - lam) * lower / lam + (F * R / s - 1) * val > F * R * (b + eps / s)
    B, P, J, X, Y, T, W, U, V = [Affine(Q(int(i == j)) for j in range(9)) for i in range(9)]
    r = e * B + P - J
    L = B + Y / lam
    H = P + X
    rows = [
        P,
        J,
        X,
        F * (R - e) * B - F * P - (1 - F) * J,
        r - Y,
        (1 - a) * Y + (1 + mu) * J - g * (B + X),
        (1 + mu) * J - (F - a) * (R * (B + X) - Y),
        T,
        T - F * (R * B - Y) - Y + e * B,
    ]
    Dn = (
        (1 - a) * Y
        + (1 + mu) * (e * B - Y)
        - g * (B + k * L - H - P)
        + (1 + mu - g) * (H - b * (k * L - H))
    )
    out = []

    def verify(goal, support):
        out.append(str(certify(rows, goal, support)))

    verify(Y / lam - b * B - H, (1, 4, 5, 6))
    verify(L - b * (B + r / lam) - H, (4, 5, 6, 7))
    verify(k * L - H, (4, 5, 6, 7))
    verify((-1) * Dn, (4, 5, 6, 7))
    for corr, last in [(b * r / lam, (4, 5, 6, 7, 9)), (r - B, (4, 5, 6, 8, 9))]:
        cash = (1 + mu) * P + lam * X - mu * (k * L + corr)
        D0 = B - Y + cash
        D1 = (1 - a) * Y + (1 + mu) * (e * B - Y) - g * (B - cash / s) + (1 + mu - g / s) * T
        verify((-1) * D0, (1, 3, 4, 6))
        if corr == r - B:
            verify((-1) * D1, last)
    J2 = e * B - Y + T
    Z = (e - a * lam) * B - (1 + a) * V + m * U + (1 + mu) * T
    cash = (1 + mu) * P + lam * X - mu * (k * L + b * r / lam)
    rows = rows[:7] + [
        T,
        H - T,
        J2 - F * (R * B - Y),
        W,
        U - W,
        Y - V,
        (1 - a) * V + (1 + mu) * J2 - g * (B + U),
        (1 + mu) * J2 - (F - a) * (R * (B + U) - V),
        cash + s * W - T,
    ]
    assert h - s > b * R / lam and (1 + mu) * m >= g
    verify(V - B, (4, 6, 7, 10, 12, 13, 14, 16))
    verify(h * W - T - b * B, (4, 5, 6, 7, 10, 16))
    verify(k * L - T, (4, 5, 6, 7, 12, 13, 14, 16))
    verify(s * (B + U) - Z, (4, 5, 6, 7, 10, 12, 14, 16))
    verify(g * (B + U) - (1 - a) * V - (1 + mu) * Z, (4, 5, 6, 7, 10, 12, 14, 16))
    return out


def cases():
    for mode in ("alive", "loss", "cancel"):
        yield mode, trialrows(mode)
    yield "discount", trialrows(n=0)
    yield "weak", trialrows("loss", p=11, d=26, n=23, part=Q(2))
    yield "shifted", trialrows(shift=Q(1, 10))
    yield "collision", collision()
    yield "hold_loss", collision(lost=True)
    yield "hold_debt", hold_debt()
    yield "guard_forward", guard_forward()
    for mode in ("take", "keep", "lost"):
        yield "guard_" + mode, guard(mode)
    for _, rows in histories():
        yield None, rows
    # Re-entry with a partially retained set of prepaid service slots.
    yield (
        "chain",
        [
            (17 if t < 2 else 0,)
            + ((36,) if t >= 1 else ())
            + ((9 if t < 23 else 0,) if t >= 22 else ())
            for t in range(41)
        ],
    )
    for mode, y in [("normal", Q(5, 2)), ("forward", 2)]:
        yield mode, [(5,), (5, 6), (5, 6, 10)] + [(5, y, 10)] * 5
    yield (
        "excess",
        [
            (8,),
            (8, 10),
            (8, 10, 8),
            (8, 10, 8, 4),
            (8, 10, 8, 4, 7),
            (0, 10, 8, 4, 7, 9),
            (0, 10, 8, 4, 7, 9),
            (0, 10, 8, 4, 7, 9),
            (0, 10, 8, 4, 7, 9),
            (0, 10, 0, 4, 7, 9),
        ],
    )
    # Use a second family with many near-ties, interrupted plans and whole drops.
    rng = Random(12908)
    for _ in range(300):
        n = rng.randint(3, 7)
        vals = [rng.randint(2, 10) for _ in range(n)]
        rows = []
        for i in range(n + 5):
            if i and rng.randrange(8) < 5:
                vals[rng.randrange(min(i, n))] = 0
            rows.append(tuple(vals[: i + 1]))
        yield None, rows


# A hand-built internal state tests the coupled branch separately from full histories.
def synthetic():
    a = Couple()
    p = Q(1000)
    v = Q(1570) / LAMBDA
    W = Q(540)
    start = Q(600)
    e = start + v
    a.now = start
    anchor = File(1, (Unit(0, start, e),), e)
    main = File(2, (Unit(1, e, e + p),), e + p)
    expired = Wallet(4, (Unit(2, start - W, start),), start, Q(0))
    old = Q(10)
    incoming = [
        Wallet(1 << i, (Unit(i, start, start + old),), start + old, BETA * old)
        for i in range(3, 303)
    ]
    a.weights = [v, p, W] + [old] * 300
    a.choose(anchor, [expired, *incoming], main, p, Q(353), Q(53), W, retry=True)
    assert a.stats["pair"] == 1
    phase = a.pools.pop()
    a.now = phase.wake
    a.settle(phase)
    assert a.stats["paired"] == 1 and a.records[-1][-1] == Q(531, 2)
    return [list(map(str, row)) for row in a.records]


def audit():
    certificate = constants()
    tally, kv, examples = Counter(), Counter(), {}
    for name, rows in cases():
        policy, path = run(rows)
        result = score(as_batches(rows, False), path)
        assert policy.cost == result.cost
        assert policy.cost <= 3 * (policy.B0 + policy.S) + policy.G + policy.loss
        if len(policy.weights) <= 3:
            opt = cover_dp(as_batches(rows, False)).cost
            assert policy.B0 + policy.S + policy.G <= opt
            assert opt <= policy.cost <= (3 + SIGMA) * opt
            tally["exact_cover"] += 1
        tally.update(policy.stats)
        tally["traces"] += 1
        if name is not None:
            tags = {
                "alive": "refund",
                "loss": "kept",
                "cancel": "swallowed_bridge",
                "discount": "discount_repaid",
                "shifted": "retried",
                "weak": "weak",
                "hold_loss": "hold_loss",
                "hold_debt": "hold_debt",
                "guard_forward": "guard_forward",
                "collision": "fired_hold",
                "guard_take": "withdrawn",
                "guard_keep": "fired_guard",
                "guard_lost": "guard_paid",
            }
            if name in tags:
                assert policy.stats[tags[name]]
            examples[name] = {
                "cost": str(policy.cost),
                "loss": str(policy.loss),
                "paid_spare": str(policy.paid_spare),
                "events": [list(map(str, x)) for x in policy.records],
            }

    def replay(xs):
        algorithm = CoupleLSM()
        path = [algorithm.next_frame(f) for f in frames(xs)]
        result = score(xs, path)
        assert result.cost <= algorithm.virtual.cost
        kv["gets"] += verify_kv_reads(xs, path)
        kv["traces"] += 1
        kv["steps"] += len(xs)
        if len(algorithm.virtual.weights) <= 3:
            opt = cover_dp(xs).cost
            assert opt <= result.cost <= (3 + SIGMA) * opt
            kv["exact_cover"] += 1

    for seq in product(
        (None, KV("x", 5), KV("x", 3, expires=3, tombstone=1), KV.delete("x", 0), KV("y", 11)),
        repeat=3,
    ):
        replay((*seq, None, None))
    rng = Random(592143)
    for _ in range(240):
        xs = []
        for t in range(1, 15):
            batch = []
            for j in range(rng.choice((0, 0, 1, 1, 2))):
                key = rng.randrange(4)
                size = rng.choice((0, 1, 2, 5, 13))
                batch.append(
                    KV.delete(key, size)
                    if rng.randrange(4) == 0
                    else KV(
                        key,
                        size,
                        expires=t + rng.randrange(6),
                        tombstone=rng.randrange(size + 1),
                        value=str((t, j)),
                    )
                )
            xs.append(tuple(batch))
        replay(xs)
    assert all(
        tally[k]
        for k in (
            "forward",
            "below_zero",
            "normal_paid",
            "delay",
            "refund",
            "kept",
            "swallowed_bridge",
            "discount_repaid",
            "archived",
            "spare_released",
            "fired_defer",
            "guard_paid",
            "withdrawn",
            "short_release",
            "fired_hold",
        )
    )
    return {
        "sigma": str(SIGMA),
        "beta": str(BETA),
        "affine_residuals": certificate,
        "synthetic_pair": synthetic(),
        "decreasing": dict(tally),
        "lsm": dict(kv),
        "examples": examples,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    result = audit()
    path = Path(__file__).with_name("couple.json")
    if parser.parse_args().save:
        path.write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
