"""Exact threshold and hidden-boundary checks for the grouped LSM policy."""

from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json

from scheduling.survival_policy import Policy, Y, cdf, union


def local(c):
    cap = 1 / (1 + Y)
    assert cdf(cap.numerator, cap.denominator) == 1 and cap < Q(4, 5)
    for a in [*range(1, 65), 96, 252, 9072]:
        reads = Q(0)
        prior = Q(0)
        for j in range(1, 2 * a + 1):
            f = cdf(j, a)
            assert prior <= f <= 1
            reads += 1 - f
            cost = reads + a * f
            assert cost <= min(Y * a + (1 + Y) * j, (1 + Y) * a)
            if 5 * j >= 4 * a:
                assert f == 1
            prior = f
            c["thresholds"] += 1


def price(file, weights):
    s = file & ~(file >> 1)
    ans = 0
    while s:
        bit = s & -s
        i = bit.bit_length() - 1
        if i % 2 == 0:
            ans += weights[i // 2]
        s -= bit
    return ans


def run_trace(blocks, point, c):
    alg = Policy(point)
    weights = []
    U = 0
    last = set()
    cost = 0
    ticks = []
    for weight, remove, duration in blocks:
        for _ in range(duration):
            if weight is not None:
                U |= 1 << (2 * len(weights)) | (remove << 1)
                weights.append(weight)
            files, write = alg.step(weight, remove)
            out = set(files)
            assert union(files) == U and len(files) == len(out)
            assert sum(price(f, weights) for f in out - last) == write
            if weight is None and alg.clock == 1:
                ticks.append((len(weights), alg.a))
            if weight is None and write:
                c["merges"] += 1
            cost += write + len(files)
            last = out
            c["physical_frames"] += 1
    c["paths"] += 1
    return ticks, cost


def short_examples(c):
    # One test, followed by the next positive insertion and all zero successors.
    # Integrate over the actual common uniform draw, including every CDF jump.
    for n, a in ((6, 36), (7, 42)):
        keys = sum(1 << (2 * i) for i in range(n))
        endpoints = sorted({Q(0), Q(1)} | {cdf(j, a) for j in range(1, a + 1)})
        for T in (1, a // 2, a - 1, a, a + 1, 2 * a):
            seq = [(a, 0, 1)] * n + [(None, 0, T), (a, keys, 1)]
            average = Q(0)
            for x, y in zip(endpoints, endpoints[1:]):
                _, cost = run_trace(seq, x, c)
                average += (y - x) * cost
            lower = (n + 1) * a + n * min(T, a)
            assert average <= (1 + Y + Q(2, 6) + Q(1, 5)) * lower
            c["integrated_traces"] += 1


def chained(c):
    a = 252
    n = 36
    A = a * n
    # Five older groups plus one group that has not been combined yet.
    # No insertion or external hint separates the two consecutive waits.
    for initial in (a, 2 * a - 1, 2 * a):
        for next_time in (1, a, A - 1, A, 2 * A):
            for leaf_only in (True, False):
                seq = []
                if leaf_only:
                    for _ in range(5):
                        seq.extend([(a, 0, 1)] * n)
                        seq.append((None, 0, a))
                    birth = 6 * n
                else:
                    seq.extend([(A, 0, 1)] * 5)
                    birth = n + 5
                seq.extend([(a, 0, 1)] * n)
                seq.append((None, 0, initial + next_time))
                keys = sum(1 << (2 * i) for i in range(birth))
                # If the upper trial survives, keep it live past the new arrival.
                seq.append((a, keys if next_time < A else 0, 1))
                for point in (Q(0), Q(1, 2), Q(99999, 100000)):
                    ticks, _ = run_trace(seq, point, c)
                    expected = [(n * (i + 1), a) for i in range(5)] if leaf_only else []
                    expected.append((birth, a))
                    if initial + next_time > 2 * a:
                        expected.append((birth, A))
                        c["upper_seen"] += 1
                    else:
                        c["upper_skipped"] += 1
                    assert ticks == expected
                c["chain_traces"] += 1


def run():
    c = Counter()
    local(c)
    short_examples(c)
    chained(c)
    return dict(rate=str(1 + Y), checks=dict(c))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == data
