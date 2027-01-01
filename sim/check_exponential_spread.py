"""Rational endpoint audit and independent snapshot checks for EXPONENTIAL_SPREAD.md."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb

from .pascal import layers, retain, volume


@lru_cache(None)
def near_one(x):
    """Bracket log(x) by the atanh series with a geometric tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    v = Q(0)
    for i in range(20):
        v += 2 * z ** (2 * i + 1) / (2 * i + 1)
    return v, v + 2 * z**41 / (41 * (1 - z * z))


def log_bounds(x):
    x = Q(x)
    if x < 1:
        a, b = log_bounds(1 / x)
        return -b, -a
    bits = 0
    while x >= 2:
        x /= 2
        bits += 1
    lower, h = near_one(x)
    p, q = near_one(Q(2))
    return lower + bits * p, h + bits * q


def lo(x):
    return log_bounds(Q(x))[0]


def hi(x):
    return log_bounds(Q(x))[1]


def constants():
    k = 2**12
    lower = lo(2 * k)
    assert lower > 9
    # Constants in the recurrence for the activation horizon.
    assert hi(36 * 18**2) <= 8 * lo(4)
    assert 2 * hi(33) < 6 * lo(4)
    assert hi(2) / 2 + hi(3) / 3 < 1
    bound = (
        hi(k + 1)
        + 5 * (Q(k, 512) + hi(2))
        + 32 * hi(k)
        + Q(5, 2) * hi(k) ** 2
        + 5
        + (5 * hi(4) + hi(400)) * (1 + hi(k))
    )
    assert bound < Q(k, 6)
    assert lo(Q(508, 3)) > 5 and lo(127) > 1
    # Tail estimate for an activated subtree.
    assert lo(Q(2 * k, k + 1)) > Q(1, 2) and hi(2 * k) ** 2 < 2 * k
    assert Q(1, 1) / lo(2) < 3
    assert Q(3, 4) < Q(15, 16)
    # The three root cases.
    assert 5 * Q(k, 256) > 9 * hi(k + 1)
    assert lo(1 + Q(4 * (k - 1), k)) > Q("1.6")
    assert lo(1 + Q(k - 1, k)) > Q("0.69")
    assert (Q("0.4") * Q(8, 13) * 5 - 1) * 16 > hi(8)
    assert (Q("0.4") * Q("0.69") / 4 - Q(1, 256)) * k > hi(8)
    assert Q("0.4") * (k - 1) / 2 - k * Q(1, 6) > Q(k, 256) + hi(4)
    assert Q(4, 16) == Q(".25") and Q(9, 16) * lower + Q(8, 3) < Q(15, 16) * lower
    # Lower envelope for d_k.
    assert 3 + 255 * lo(256) > 5 * 256
    assert 3 - hi(k) + (k - 256) * lo(4) > Q("1.28") * k
    assert lo(k) + lo(lo(k) + Q(".28")) - 2 > Q(15, 16) * hi(2 * k)
    print("all rational endpoint bounds passed for k >= 4096")


def snapshot_checks():
    # Charge a snapshot once and then follow the online schedule. Try every
    # activation date. Direct integer masks separately count writes per record.
    checks = 0
    for slots in range(1, 13):
        stack = []
        steps = []
        for i in range(1, 97):
            keep = retain(slots, i)
            mask = sum(stack[keep:]) | (1 << (i - 1))
            stack[keep:] = [mask]
            assert sum(stack) == (1 << i) - 1 and len(stack) <= slots
            assert all(a & b == 0 for z, a in enumerate(stack) for b in stack[z + 1 :])
            steps.append((mask, tuple(stack)))
        for start in range(96):
            count = [0] * 96
            for n in range(start, 96):
                mask, layout = steps[n]
                if n == start:
                    mask = sum(layout)
                while mask:
                    bit = mask & (-mask)
                    mask ^= bit
                    count[bit.bit_length() - 1] += 1
                assert 1 <= min(count[: n + 1]) <= max(count) <= layers(slots, n + 1)
                checks += 1
    for units in range(16, 16 * 16 + 1):
        m = Q(units, 16)
        h = int(254 * m)
        h += int(h < 254 * m)
        for t in range(1, 1 + (2 * units + 15) // 16):
            v = comb(h + t, t) - 1
            assert volume(h, t) == v
            assert lo(v) >= 5 * min(t, 2 * m)
    print("activation dates and prefixes", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    constants()
    snapshot_checks()
