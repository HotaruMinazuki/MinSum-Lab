"""Exact prefix checks for the biased switch in GROWING_SPREAD, section 1.

Both virtual costs include the new batch. The extra amount on either side
can be any rewrite charge. A switch pays for a fresh snapshot of all mass,
even if the current state would allow reuse. No asymptotic step is tested by
substituting small capacities for the theorem's unspecified large k.
"""

from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random


def audit(rows, alpha):
    a, b = alpha.numerator, alpha.denominator
    assert 0 < a <= b
    left = right = mass = cost = 0
    on_left = False
    last_left = last_right = None
    switches = 0
    for w, x, y in rows:
        assert min(w, x, y) >= 0
        left += w + x
        right += w + y
        mass += w
        if on_left and b * left > a * right:
            assert last_right is None or right > 2 * last_right
            last_right = right
            on_left = False
            cost += mass
            switches += 1
        elif not on_left and a * right > 2 * b * left:
            assert last_left is None or left > 2 * last_left
            last_left = left
            on_left = True
            cost += mass
            switches += 1
        else:
            cost += w + (x if on_left else y)
        assert a * cost <= (2 * b + 5 * a) * left
        assert b * cost <= (b + 4 * a) * right
        if on_left:
            assert b * left <= a * right
        else:
            assert a * right <= 2 * b * left
    return switches


def fixed_arithmetic():
    # ln(3U)<32 by the first 61 positive Taylor terms. A decreasing
    # square tail from j=8 is <= 1/7 by the integral test.
    U, D = 10**13, 10**6
    assert 3 * U < sum(F(32**j, factorial(j)) for j in range(61))
    assert 8 * sum(F(1, j) for j in range(1, 8)) + F(28, 7) < 25
    assert 32 + 25 + 1 < 64 - 1
    assert 4 * 86 * D < U // 16
    assert 8 * 208 * 3**2 * 50 < D  # use e < 3
    for j in range(1, 401):
        p = 1 - (1 - F(1, j)) ** 8
        assert F(8, j) - F(28, j * j) <= p <= F(8, j)
    # Verify the variable-width telescoping identity with a small layout.
    H = a = sum_e = loss = F(0)
    for j in range(1, 25):
        h = 7 * j**8 // 4 - H
        H += h
        d = F(1, 8 * j * j) + F(1, 300)
        e = a + 1 - d
        a += (1 - 2 * d) * h / H
        sum_e += h * e
        loss += h * d
        assert sum_e == H * a + loss
        assert sum_e >= H * (a + d)


def test():
    fixed_arithmetic()
    choices = ((1, 0, 0), (1, 7, 0), (1, 0, 8), (0, 0, 51), (0, 51, 0), (0, 0, 0))
    cases = prefixes = longest = 0
    for alpha in (F(1), F(1, 4), F(1, 16), F(3, 10)):
        for history in product(choices, repeat=6):
            longest = max(longest, audit(history, alpha))
            cases += 1
            prefixes += len(history)
    rng = Random(7052517)
    for j in range(1, 65):
        alpha = F(1, 4 * j * j)
        for trial in range(10):
            seq = [
                (
                    rng.randrange(1, 40),
                    rng.getrandbits(2 * i + 1),
                    rng.getrandbits(2 * i + 1) * j * j,
                )
                for i in range(50)
            ]
            longest = max(longest, audit(seq, alpha))
            cases += 1
            prefixes += len(seq)
        # Force a switch every step, including the first step.
        k = 20 * j * j
        seq = [(1, k**i if i % 2 == 0 else 0, k**i if i % 2 else 0) for i in range(1, 41)]
        assert audit(seq, alpha) == len(seq)
        cases += 1
        prefixes += len(seq)
    return cases, prefixes, longest


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    cases, prefixes, longest = test()
    print(
        dict(inputs=cases, prefixes=prefixes, max_unforced_switches=longest, forced_switches=40)
    )
