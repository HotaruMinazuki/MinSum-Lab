"""Exact prefix, unrestricted offline and LSM replay checks for three_scans.py."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from check_paired import as_batches, score, cover_dp
from check_relay import histories
from three_scans import ThreeScansLSM, SIGMA, ETA, TMAX, UMAX, SLOPE, MARGIN, RMAX, run
from sim import KV, frames, verify_kv_reads


def hard(mode, n=29, portion=Q(1), shift=Q(0), survivor=Q(0), retain=False):
    # Strictly descending deadlines make separate singletons. The first
    # record of each early file can disappear before the front closes.
    T = n + 10
    f = T + 27
    rows = []
    for step in range(f + (20 if not n else 4)):
        v = []
        for j in range(min(step + 1, n)):
            v.extend(
                [
                    0 if step > T else f - j - shift,
                    0 if step >= f and mode == "kept" else portion + shift + Q(n - j, 10000),
                ]
            )
        if step >= n:
            v.extend([10 if retain or step <= T else 0, 27 if step <= T else survivor])
        if step >= T:
            v.append(Q(283, 7))
        if step >= f and mode == "cancel":
            v.append(40)
        rows.append(tuple(v))
    return rows


def fixtures():
    yield "discount", hard("discount", 0)
    for mode in ("kept", "promoted", "cancel"):
        yield mode, hard(mode)
        yield mode + "_live", hard(mode, 36, Q(4, 5), Q(1, 500), Q(1, 10), True)


def constants():
    s, e, a = SIGMA, ETA, SLOPE
    m, radius = MARGIN, RMAX
    k = m - s
    assert m == 1 - s * e and s * radius == m
    assert TMAX == radius - e and UMAX == a * TMAX / (1 - a)
    assert UMAX < s and TMAX * (2 + 1 / e) < 1
    assert e * UMAX < s * (1 + e)
    # Entries of each row are coefficients of (1,T,U,X,Y).
    nonnegative = [
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
        (a * (radius - e), -a, a - 1, 0, 0),
        (e, 1, -1, 0, -1),
        (-(a - s) * radius, 0, e, -(a - s) * radius, a - s),
    ]

    def certify(goal, weights, extra=(0, 0, 0, 0, 0)):
        rows = nonnegative + [extra]
        assert len(rows) == len(weights) and all(z >= 0 for z in weights)
        assert tuple(sum(z * row[i] for z, row in zip(weights, rows)) for i in range(5)) == goal

    certify(
        (k, -m * (1 + 1 / s), 0, -m * (1 / s - 1 - e), k),
        [Q(49113, 61600), Q(1278, 1375), Q(8307, 1760), 0, Q(71, 100), 0],
    )
    common = [Q(166157, 1058400), 0, Q(5751, 1120), Q(1917, 7700), Q(2627, 1540)]
    certify(
        (k, -m * (1 + 1 / s), 0, -m / s, k), common + [Q(745463, 1164240)], (0, 1, 0, -e, 0)
    )
    certify(
        (k, -m * (1 + (1 + 1 / e) / s), 0, 0, k),
        common + [Q(554297, 1164240)],
        (0, -1, 0, e, 0),
    )


def cases():
    yield from fixtures()
    yield "middle", hard("middle", 55, Q(53, 100), Q(1, 100))
    yield "repeat", hard("kept", 31, Q(9, 10), Q(1, 80))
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
    constants()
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
            expected = {
                "kept": "kept",
                "promoted": "promoted",
                "cancel": "swallowed_bridge",
                "discount": "discount_repaid",
            }
            key = name.split("_")[0]
            if key in expected:
                assert policy.stats[expected[key]]
                if name.endswith("_live"):
                    assert policy.records[0][5] > 0 and policy.records[0][-1] > 0
            if name == "excess":
                assert policy.stats["strict_excess"] > 0
            examples[name] = {
                "cost": str(policy.cost),
                "loss": str(policy.loss),
                "paid_spare": str(policy.paid_spare),
                "strict_excess": policy.stats["strict_excess"],
                "events": [list(map(str, x)) for x in policy.records],
            }

    def replay(xs):
        algorithm = ThreeScansLSM()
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
            "forward_paid",
            "normal_paid",
            "kept",
            "middle",
            "invariant_only",
            "restart_discount",
            "promoted",
            "swallowed_bridge",
            "discount_repaid",
            "archived",
            "spare_released",
            "fired_defer",
            "strict_excess",
        )
    )
    return {
        "sigma": str(SIGMA),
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
    path = Path(__file__).with_name("three_scans.json")
    if parser.parse_args().save:
        path.write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
