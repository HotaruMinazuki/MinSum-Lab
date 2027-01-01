"""Exact prefix tests of the two-arrival algorithms and a separate offline DP."""

import json
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from scheduling.two_total import TwoBatch, rates

FAMILIES = tuple(
    frozenset(j for j in range(1, 4) if i >> (j - 1) & 1)
    for i in range(8)
    if i & 4 or i & 3 == 3
)


def offline(b, P, seq):
    # From the second arrival on, the two items jointly cost c.
    # Singletons cost min(P-b,c), min(b,c). All redundant covers are available.
    z = {frozenset([1]): 0}
    for c in seq:
        table = (0, min(P - b, c), min(b, c), c)
        z = {
            f: len(f) + min(old + sum(table[j] for j in f - g) for g, old in z.items())
            for f in FAMILIES
        }
        yield min(z.values())


def trace(a, b, P, seq, theta, constants, off=None):
    alg = TwoBatch(a, b, P, theta, constants)
    D, x = constants
    p = P - b
    B = a * theta + b
    det = B + (p if alg.merged else 0)
    exp = B + p * alg.initial
    h = p
    for j, c in enumerate(seq):
        h = min(h, j + c)
        tau = min(j + 1, h)
        opt = B + (j + 1) + tau
        if off is not None:
            assert off[j] + a * theta == opt
        before = alg.prob
        old = alg.merged
        one, F = alg.step(c)
        assert before <= F <= 1 and 0 <= F
        # Charge the full price even for a switch during the first query.
        det += 2 - int(one) + c * int(one and not old)
        exp += 2 - F + c * (F - before)
        assert det <= (1 + D) * opt, (det, opt, a, b, P, seq, j, constants)
        assert exp <= (1 + x) * opt, (exp, opt, a, b, P, seq, j, constants)
        if tau < j + 1:
            assert F >= 1 - x
    return len(seq)


def run():
    constants = {t: rates(t) for t in [Q(0), Q(1, 2), Q(1)]}
    assert len(FAMILIES) == 5 and constants[Q(1)][0] == Q(1, 2)
    assert constants[Q(1)][1] == Q("0.178734680910")
    n = s = fractional = 0
    for P in range(7):
        for b in range(P + 1):
            for rev in combinations_with_replacement(range(P + 1), 4):
                a = P - b
                row = (P, *reversed(rev))
                costs = tuple(offline(b, P, row))
                n += 1
                for t, r in constants.items():
                    s += trace(a, b, P, row, t, r, costs)
    # A drop after a fractional time to breakeven, expensive late drops,
    # half frames, old prices larger than the update-time premium.
    for k in range(1, 22):
        for d in (1, 2, 3, 7):
            P = Q(k * 8, 7)
            for e in [0, 1, 2, 4, 7, 8]:
                b = e * P / 8
                a = P - b + Q(d - 1, 13)
                row = [P] * d + [P / 3] * 2 + [P / 5] * 12 + [Q(0)] * 2
                for t, r in constants.items():
                    fractional += trace(a, b, P, row, t, r)
    return {
        "covers": len(FAMILIES),
        "dp_traces": n,
        "dp_prefixes": n * 5,
        "policy_prefixes": s,
        "fractional_policy_prefixes": fractional,
        "excess_bounds": {str(t): [str(z) for z in r] for t, r in constants.items()},
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    path = Path(__file__).with_suffix(".json")
    assert json.loads(path.read_text(encoding="utf8")) == data
