"""Exact common moves for equal-weight bursts of length four to six.

All vertices are integer tuples. Money at a vertex uses a common denominator.
No LP library, tolerances, or sampled waiting times are needed.
"""

from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
from math import gcd
from pathlib import Path
from argparse import ArgumentParser

# Numerator and denominator of R, entry credits in hundredths. The n=0 root
# below denotes a special bootstrap, not the first all-zero state.
PROBLEMS = {
    4: (7, 4, [0, 0, 75, 125, 125, 75, 0]),
    5: (44, 25, [0, 0, 71, 105, 113, 73, 54, 0]),
    6: (71, 40, [0, 0, 83, 13, 0, 0, 0, 0]),
}


def pack(den, own, cov):
    """Store h + R times each comparator bill, minimizing per stack."""
    div = gcd(den, own, *cov.values())
    return den // div, own // div, tuple(sorted((s, x // div) for s, x in cov.items()))


def advance(p, q, point, a):
    d, own, cov = point
    updated = {}
    for stack, x in cov:
        for j in range(len(stack) + 1):
            w = a + sum(stack[j:])
            state = stack[:j] + (w,)
            price = q * x + p * d * w
            updated[state] = min(price, updated.get(state, price))
    return pack(q * d, q * (own + a * d), updated)


def vertex(p, q, point, fee, k, time):
    """Reach the next arrival with k held until time. fee includes intervening writes."""
    d, own, cov = point
    num, den = time.numerator, time.denominator
    g = fee.denominator
    return pack(
        d * den * q * g,
        (own * den * g + d * (k * num * g + fee.numerator * den)) * q,
        {s: (x * den * q + p * len(s) * d * num) * g for s, x in cov},
    )


def initial(p, q, h, n):
    if n:
        return pack(100, 0, {(n,): h[n]})
    # A fresh two-positive-batch bootstrap with online charges 1+2.
    return advance(p, q, pack(q, 2 * q, {(1,): p}), 1)


def legal(p, q, n, slack, x, a, point, tail, mid):
    """Map each possible mode to times (early join, full merge), checked exactly."""
    d, own, cov = point
    amount = sum(x)
    k = 1 + len(x)
    m = n + amount
    f = {}
    for s, w in cov:
        r = len(s)
        f[r] = min(f.get(r, w), w)

    def fits(time, fee, reads, final=False):
        # Own cost up to the last instantaneous operation. Endpoint coverage
        # against all comparator lines; all time rates below are file counts.
        u, v = time.numerator, time.denominator
        return all(
            ((own + d * fee - w) * v * 100 + d * v * slack * int(final)) * q
            <= 100 * d * u * (p * r - q * reads)
            for r, w in f.items()
        )

    found = {}
    zero = Q(0)
    if not fits(zero, 0, k):
        return found
    deadline = max(Q(q * (f[1] - w), d * p * (j - 1)) for j, w in f.items() if j > 1)
    assert deadline >= 0
    if len(x) == 1:
        if fits(deadline, m, 2, True):
            found["sole"] = (None, deadline)
        return found
    fee = amount - a
    if fits(zero, fee, k) and fits(deadline, m + fee, 2, True):
        found["now"] = (zero, deadline)
    if not tail and fits(deadline, m, k, True):
        found["wait"] = (None, deadline)
    y = max(
        [zero]
        + [
            Q(q * (own + d * amount - w), d * (p * j - q * k))
            for j, w in f.items()
            if p * j > q * k
        ]
    )
    if y <= deadline and fits(y, amount, k):
        if mid:
            available = min(
                Q(w - own, d)
                + r * Q(p, q) * deadline
                - 2 * deadline
                - m
                - amount
                - Q(slack, 100)
                for r, w in f.items()
            ) / (k - 2)
            cap = min(
                available,
                deadline,
                *[
                    Q((w - own - amount * d) * q, (q * k - p * r) * d)
                    for r, w in f.items()
                    if q * k > p * r
                ],
            )
            if cap >= y:
                y = (y + cap) / 2
                assert fits(y, amount, k)

        # The rent at k before y and at 2 afterwards is 2D+(k-2)y.
        if fits(deadline, m + amount + (k - 2) * y, 2, True):
            found["later"] = (y, deadline)
    return found


def tree(b, n):
    """Return a certified tree, using each type throughout one vertex polytope."""
    p, q, h = PROBLEMS[b]
    tail = n == len(h) - 1
    root = n or 2

    @lru_cache(None)
    def branch(prev, x, depth, a):
        current = [advance(p, q, v, a) for v in prev]
        sx = x[:-1] + (a,) if x and x[-1] == 0 else x + (a,)
        k = 1 + len(sx)
        m = root + sum(sx)
        options = [
            legal(p, q, root, h[m] if m < len(h) else 0, sx, a, v, tail, b == 6)
            for v in current
        ]
        moves = [mode for mode in options[0] if all(mode in opt for opt in options)]
        for mode in moves:
            evidence = (mode, len(current))
            if depth == b:
                return evidence, ()
            groups = {}
            for v, opt in zip(current, options):
                y, D = opt[mode]
                z = (sum(sx),)
                if mode in {"sole", "wait"}:
                    rows = [(sx, 0, k, (Q(0), D))]
                elif mode == "now":
                    rows = [(z, sum(sx) - a, 2, (Q(0), D))]
                else:
                    assert mode == "later"
                    rows = [
                        (sx, 0, k, (Q(0), y)),
                        (z, sum(sx), k, (y,)),
                        (z, sum(sx) + (k - 2) * y, 2, (D,)),
                    ]
                for files, fee, rate, times in rows:
                    for t in times:
                        assert rate == k or t == D or mode == "now"
                        new = vertex(p, q, v, fee, rate, t)
                        groups.setdefault(files, set()).add(new)
            children = []
            for files, pts in groups.items():
                for arrival in (0, 1):
                    sub = branch(tuple(sorted(pts)), files, depth + 1, arrival)
                    if sub is None:
                        break
                    children.append(sub)
                else:
                    continue
                break
            else:
                return evidence, tuple(children)
        return None

    start = (initial(p, q, h, n),)
    rows = tuple(branch(start, (), 1, a) for a in (0, 1))
    assert None not in rows, (b, n)
    return rows


def measure(results, stats):
    for (mode, points), children in results:
        stats["nodes"] += 1
        stats["vertices"] += points
        stats[mode] += 1
        measure(children, stats)


def encode(nodes):
    return "".join(mode[0] + encode(next_nodes) for (mode, _), next_nodes in nodes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use normal Python without -O")
    ap = ArgumentParser()
    ap.add_argument("--generate", action="store_true")
    options = ap.parse_args()
    lines = []
    for b, (p, q, h) in PROBLEMS.items():
        stats = Counter()
        for n in (0, *range(2, len(h))):
            result = tree(b, n)
            lines.append(f"{b} {n} {encode(result)}")
            measure(result, stats)
            print(b, n, stats["nodes"], stats["vertices"], flush=True)
        print(b, Q(p, q), dict(stats), flush=True)
    path = Path(__file__).with_name("equal_tree.txt")
    if options.generate:
        path.write_text("\n".join(lines) + "\n", encoding="ascii", newline="\n")
    assert path.read_text(encoding="ascii").splitlines() == lines
