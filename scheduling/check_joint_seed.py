"""Exact prefix, unrestricted offline and LSM replay checks for joint_seed.py."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from check_paired import as_batches, score, cover_dp
from check_relay import histories
from joint_seed import JointSeedLSM, SIGMA, ETA, TMAX, UMAX, GAMMA, SLOPE, MARGIN, RMAX, run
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
    for mode in ("kept", "renew", "cancel"):
        yield mode, hard(mode)
        yield mode + "_live", hard(mode, 36, Q(4, 5), Q(1, 500), Q(1, 10), True)


def renewal(
    n=10,
    portion=Q(43, 10),
    C=Q(44, 25),
    survivor=Q(3, 5),
    more=0,
    sweep=Q(13, 10),
    d=Q(123, 4),
    v=Q(35, 2),
):
    n += more
    T = n + 10
    f = T + d
    rows = []
    for step in range(int(f) + 18):
        vals = []
        for j in range(min(step + 1, n)):
            if j < more:
                vals.extend([f + portion - j if step <= T else 0, sweep + Q(more - j, 10000)])
                continue
            extra = C if j == n - 1 else Q(0)
            live = step <= f
            vals.extend(
                [
                    f - j - extra if step <= T else 0,
                    portion + extra + Q(n - j, 10000)
                    if live
                    else survivor
                    if j == n - 1
                    else 0,
                ]
            )
        if step >= n:
            vals.extend([0 if step > T else 10, d if step <= T else 0])
        if step >= T:
            vals.append(d + v)
        rows.append(tuple(vals))
    return rows


def dual(d=Q(1511, 50), late=Q(667, 100), width=Q(116, 100), n=22, live=Q(7, 2), erase=False):
    v = d - Q(66, 5)
    P = v - Q(8, 25) * (10 + d)
    small = (v + 10 - P - 2 * late) / 2
    lengths = [late + Q(1, 500), late + Q(1, 1000), late, small + Q(1, 1000), small]
    assert lengths[-1] > live
    j0 = n + len(lengths)
    T = j0 + 10
    f = T + d
    rows = []
    for step in range(int(f) + 24):
        vals = []
        for j in range(min(step + 1, j0)):
            if j < n:
                x = width + Q(n - j, 10000)
                vals.extend(
                    [
                        f + late - j if step <= T else 0,
                        x if (step <= f + late or not erase) else 0,
                    ]
                )
            else:
                vals.extend(
                    [
                        f - j if step <= T else 0,
                        lengths[j - n] if step <= f else live if j == j0 - 1 else 0,
                    ]
                )
        if step >= j0:
            vals.extend([10 if step <= T else 0, d if step <= T else 0])
        if step >= T:
            vals.append(d + v)
        rows.append(tuple(vals))
    return rows


class Affine(tuple):
    def __add__(self, rhs):
        return Affine(x + y for x, y in zip(self, rhs, strict=True))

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
    s, e, g, m, a = SIGMA, ETA, GAMMA, MARGIN, SLOPE
    R = RMAX
    assert m == 1 - s * e and s * R == m and g == s * (1 + e)
    assert TMAX == R - e == Q(97, 200) and UMAX == a * TMAX / (1 - a) == Q(291, 1000)
    assert UMAX < s and e * m > g
    B, P, J, X, Y, T, W, U, V = [Affine(Q(int(j == k)) for j in range(9)) for k in range(9)]
    H = P + X
    J2 = e * B - Y + T
    rows = [
        P,
        J,
        X,
        a * TMAX * B - a * P - (1 - a) * J,
        e * B + P - J - Y,
        (1 - s) * Y + e * J - g * (B + X),
        e * J - (a - s) * (R * (B + X) - Y),
        T,
        H - T,
        J2 - a * (R * B - Y),
        W,
        W - B - Y + P + H / s - T / s,
        U - W,
        Y - V,
        (1 - s) * V + e * J2 - g * (B + U),
    ]
    D0 = (1 - s) * B - e * Y + s * P + H
    Dn = (e * e - 2 * g) * B - (2 * s + g) * Y + g * P + e * H
    results = []

    def test(goal, support):
        results.append(str(certify(rows, goal, support)))

    test(Y - H, (1, 3, 4, 6))
    test((-1) * D0, (1, 3, 4, 6))
    test((-1) * Dn, (3, 4, 6, 7))
    test(V, (4, 6, 7, 8, 10, 12, 13, 15))

    def group(z, source, limit, cost):
        test(e * W - z, source)
        test(B + Y - z, limit)
        test(e * V - (1 - s) * B - (m - s) * U - e * z, limit)
        test((2 * s + e * s) * V - (e - g) * B - (e * m - g) * U - e * e * z, cost)

    group(T, (4, 5, 6, 7, 10, 12), (3, 4, 6, 7, 12, 13, 14, 15), (4, 5, 6, 7, 12, 13, 14, 15))
    other = (3, 4, 6, 8, 12, 13, 14, 15)
    group(T + B - Y, (4, 6, 7, 8, 10, 12), other, other)
    return results


def cases():
    yield from fixtures()
    yield "double_delay", dual(live=Q(33, 10))
    yield "joint", dual()
    yield "bare_joint", dual(erase=True)
    yield "extra_reduction", dual(Q(119, 4), Q(656, 100), Q(3, 5), 44, Q(17, 4))
    yield "weak_hard", renewal(portion=Q(7, 2), C=Q(0), n=10, survivor=0)
    yield "refund_forward", renewal(portion=3, survivor=Q(22, 5), d=Q(1511, 50), v=Q(851, 50))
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
            expected = {
                "kept": "kept",
                "renew": "refunded",
                "cancel": "swallowed_bridge",
                "discount": "discount_repaid",
            }
            key = name.split("_")[0]
            if key in expected:
                assert policy.stats[expected[key]]
                if name.endswith("_live"):
                    assert policy.records[0][5] > 0 and policy.records[1][-1] > 0
            if name == "double_delay":
                assert policy.stats["delay"] == policy.stats["refunded"] == 2
                assert policy.stats["renewed_pair"] == policy.stats["restored_outside"] == 1
            if name == "refund_forward":
                assert policy.stats["refunded_forward"] == 1
            if name == "weak_hard":
                assert policy.stats["hard_after_weak"]
            if name in ("joint", "bare_joint", "extra_reduction"):
                assert policy.stats["joint"] == 1
                assert policy.stats["joint_paid"] == int(name != "bare_joint")
                assert policy.stats["extra_reduction"] == int(name == "extra_reduction")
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
        algorithm = JointSeedLSM()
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
            "refunded",
            "refunded_forward",
            "renewed_pair",
            "restored_outside",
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
        "certificate": certificate,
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
    path = Path(__file__).with_name("joint_seed.json")
    if parser.parse_args().save:
        path.write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
