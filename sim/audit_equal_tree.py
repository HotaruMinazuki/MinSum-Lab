"""Verify equal_tree.txt independently by interval costs and explicit waiting histories.

No imports from the search script. The optional interpolated replay is for a
single ordinary round, beginning just as its first batch arrives.
"""

from fractions import Fraction as Q
from itertools import accumulate
from math import lcm
from pathlib import Path
from random import Random

CASES = {
    4: (Q(7, 4), 6, {2: 75, 3: 125, 4: 125, 5: 75}),
    5: (Q(44, 25), 7, {2: 71, 3: 105, 4: 113, 5: 73, 6: 54}),
    6: (Q(71, 40), 7, {2: 83, 3: 13}),
}


def read():
    ans = {}
    for line in (
        Path(__file__).with_name("equal_tree.txt").read_text(encoding="ascii").splitlines()
    ):
        b, n, code = line.split()
        key = (int(b), int(n))
        assert key not in ans
        ans[key] = code
    assert ans.keys() == {
        (b, n) for b, (_, N, _) in CASES.items() for n in (0, *range(2, N + 1))
    }
    return ans


def parse(b, seq):
    def branch(depth):
        a = next(seq)
        assert a in "snwl"
        count = 0 if depth == b else 4 if a == "l" else 2
        return a, [branch(depth + 1) for i in range(count)]

    trees = [branch(1), branch(1)]
    assert next(seq, None) is None
    return trees


def lines(w, t):
    """Exact optimal cost per final stack height. Last arrival has not waited yet."""
    assert len(w) == len(t) + 1
    den = lcm(*(x.denominator for x in t))
    mass = list(accumulate((x * den for x in w), initial=0))
    rent = list(accumulate((x.numerator * (den // x.denominator) for x in (*t, 0)), initial=0))
    n = len(w)
    best = [[0] * (n + 1) for _ in range(n + 1)]
    last = [{} for _ in range(n)] + [{0: 0}]
    for j in range(1, n + 1):
        for i in range(j - 1, -1, -1):
            for m in range(i, j):
                cost = best[i][m] + mass[m + 1] - mass[i] + rent[j] - rent[m]
                if m == i or cost + best[m + 1][j] < best[i][j]:
                    best[i][j] = cost + best[m + 1][j]
                if j == n:
                    for h, right in last[m + 1].items():
                        value = cost + right
                        if h + 1 not in last[i] or value < last[i][h + 1]:
                            last[i][h + 1] = value
    assert best[0][n] == min(last[0].values())
    return {j: Q(c, den) for j, c in last[0].items()}


def plan(b, n, word, held, kind, state):
    R, N, credits = CASES[b]
    times, previous = state
    root = n or 2
    if n:
        f = {
            j: R * (c - n) + Q(credits.get(n, 0), 100)
            for j, c in lines((n,) + word, (0,) + times).items()
        }
    else:
        f = {j: R * c for j, c in lines((1, 1) + word, (0, 0) + times).items()}
    size = sum(word)
    final = root + size
    reserve = Q(credits.get(final, 0), 100)
    k = len(held) + 1
    start = previous + word[-1]
    D = max((f[1] - w) / (R * (j - 1)) for j, w in f.items() if j != 1)
    assert D >= 0 and (kind == "s") == (len(held) == 1)
    if n == N:
        assert kind != "w"

    def lower(t):
        return min(w + R * j * t for j, w in f.items())

    early = Q(0)
    assert start <= lower(0)
    if kind == "l":
        low = Q(0)
        high = D
        for j, w in f.items():
            if R * j > k:
                low = max(low, (start + size - w) / (R * j - k))
            elif R * j < k:
                high = min(high, (w - start - size) / (k - R * j))
            else:
                assert w >= start + size
        high = min(high, (lower(D) - reserve - start - size - final - 2 * D) / (k - 2))
        assert low <= high
        early = (low + high) / 2 if b == 6 else low
        pre = start + k * early
        assert pre + size <= lower(early)
        end = pre + size + 2 * (D - early)
        paths = [((0, start), (early, pre)), ((early, pre + size), (D, end))]
    elif kind == "n":
        now = previous + size
        assert now <= lower(0)
        end = now + 2 * D
        paths = [((0, now), (D, end))]
    else:
        end = start + k * D
        paths = [((0, start), (D, end))]
    assert end + final + reserve <= lower(D)
    return paths


def next_files(held, mode, phase):
    return (sum(held),) if mode == "n" or (mode == "l" and phase) else held


def append(held, w):
    return held[:-1] + (w,) if held and not held[-1] else held + (w,)


def audit(b, n, trees):
    total = 0

    def step(tree, word, held, vertices):
        nonlocal total
        kind, children = tree
        total += len(vertices)
        forward = [set() for _ in range(1 + (kind == "l"))]
        for v in vertices:
            for i, segment in enumerate(plan(b, n, word, held, kind, v)):
                for t, c in segment:
                    forward[i].add((v[0] + (t,), c))
        if children:
            for i, sub in enumerate(children):
                files = next_files(held, kind, i // 2)
                step(sub, word + (i % 2,), append(files, i % 2), forward[i // 2])

    for a, tree in enumerate(trees):
        step(tree, (a,), (a,), [((), 0 if n else 3)])
    return total


def replay(b, n, trees, seed):
    """Pointwise round using only previously received symbols and elapsed intervals."""
    rng = Random(seed)
    R, N, credits = CASES[b]
    mass = n or 2
    root = mass
    actual = root
    # Simulate both the certified tail origin n=N and a larger initial file.
    stretch = rng.randrange(200) if n == N else 0
    actual += stretch
    mult = {((), 0 if n else 3): Q(1)}
    word = held = times = ()
    a = rng.randrange(2)
    node = trees[a]
    own = Q(0 if n else 3)
    while True:
        word = word + (a,)
        held = append(held, a)
        kind, children = node
        entries = [(v, z, plan(b, n, word, held, kind, v)) for v, z in mult.items()]
        phase = rng.randrange(len(entries[0][2]))
        left = sum(z * rows[phase][0][0] for v, z, rows in entries)
        right = sum(z * rows[phase][1][0] for v, z, rows in entries)
        if phase + 1 == len(entries[0][2]):
            right += stretch
        # Choose a point in the interval. No more than b arrivals.
        t = (
            left + (right - left) * Q(rng.randrange(1, 100), 100)
            if children and left < right
            else right
        )
        if kind == "l" and phase:
            own += a + sum(word) + (len(held) + 1) * left + 2 * (t - left)
        elif kind == "n":
            own += sum(word) + 2 * t
        else:
            own += a + (len(held) + 1) * t
        stop = not children or left == right
        if stop and phase + 1 == len(entries[0][2]):
            own += actual + sum(word)
        prepend = (actual,) if n else (1, 1)
        past = Q(credits.get(n, 0), 100) - R * actual if n else Q(0)
        f = lines(prepend + word, (0,) * len(prepend) + times)
        bound = min(R * (v + i * t) + past for i, v in f.items())
        if stop and phase + 1 == len(entries[0][2]):
            own += Q(credits.get(actual + sum(word), 0), 100)
        assert own <= bound
        if stop:
            return len(word)
        weight = (t - left) / (right - left)
        mult = {}
        for v, z, rows in entries:
            for frac, (clock, fee) in zip((1 - weight, weight), rows[phase]):
                key = (v[0] + (clock,), fee)
                mult[key] = mult.get(key, 0) + z * frac
        assert sum(mult.values()) == 1
        held = next_files(held, kind, phase)
        times = times + (t,)
        a = rng.randrange(2)
        node = children[phase * 2 + a]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    for (b, n), code in read().items():
        roots = parse(b, iter(code))
        vertices = audit(b, n, roots)
        trials = sum(replay(b, n, roots, s) for s in range(40))
        print(b, n, len(code), vertices, trials, flush=True)
