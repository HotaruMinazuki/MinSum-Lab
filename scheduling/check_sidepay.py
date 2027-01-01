"""Exact prefix, unrestricted offline and LSM replay checks for sidepay.py."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from check_paired import as_batches, score, cover_dp
from check_relay import histories
from sidepay import (
    SidepayLSM,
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
    return [(13, 74)] + [(13, 74, 13)] * 12 + [(0, 74, 13, 100)] * 80


def guard(mode):
    original = (2, 100)
    suffix = (2, 100, 130) if mode == "take" else (2, 0) if mode == "lost" else original
    return [(2,), original] + [suffix] * 100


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
    V = g * (k - eps / s) / ((1 - a) * lam)
    assert 0 < eps < s * k and m > a * lam and (m - a * lam) * V > m * (b + eps / s)
    assert TMAX == m / a - e and UMAX == a * TMAX / (1 - a) < s
    assert h - UMAX > b * RMAX / lam
    assert g / s > 1 + mu
    checks = []
    for P, J in ((Q(0), Q(0)), (TMAX, Q(0)), (Q(0), UMAX)):
        r = e + P - J
        assert 1 < r <= RMAX
        left = (g - (1 + mu) * J) / (1 - a)
        assert 0 < left <= r and left <= e
        for y, extension in ((left, Q(0)), (e, Q(0)), (r, r - e)):
            X = ((1 - a) * y + (1 + mu) * J) / g - 1
            H = P + X
            L = 1 + y / lam
            A = (1 + mu) * P + lam * X - mu * k * L
            C = 1 - y + A
            D = (
                (1 - a) * y
                + (1 + mu) * (e - y)
                - g * (1 - A / s)
                + (1 + mu - g / s) * extension
            )
            assert y / lam > b + H and L > b * (1 + r / lam) + H
            assert k * L > H
            assert C < 0 and D < 0
            checks.append([str(q) for q in (P, J, y, X, y / lam - b - H, C, D)])
    return checks


def cases():
    for mode in ("alive", "loss", "cancel"):
        yield mode, trialrows(mode)
    yield "discount", trialrows(n=0)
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
                "shifted": "discount_repaid",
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
        algorithm = SidepayLSM()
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
        "vertices": certificate,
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
    path = Path(__file__).with_name("sidepay.json")
    if parser.parse_args().save:
        path.write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
