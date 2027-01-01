"""Whole-stream frame tests for EQUAL_TREE, including the variable-batch-weight corollary.

Replay the timers from audit_equal_tree on physical files. Check reset validity,
the number of actual updates, and every sampled prefix against a global offline
stack DP. Exhaustive coverage of the vertices is a separate test in that module.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import accumulate
from math import lcm
from random import Random

from audit_equal_tree import CASES, append, next_files, parse, plan, read


def offline(weights, waits):
    """Compute an unrestricted global comparator through the stack reduction.

    Each candidate root is the last full merge in the interval. The left
    subinterval starts with no file, as does the suffix above this root.
    """
    if not weights:
        return 0
    den = lcm(*(x.denominator for x in weights))
    W = list(accumulate((int(den * x) for x in weights), initial=0))
    T = list(accumulate(waits, initial=0))
    n = len(weights)
    cost = [[0] * (n + 1) for _ in range(n + 1)]
    for i in reversed(range(n)):
        for j in range(i + 1, n + 1):
            cost[i][j] = min(
                cost[i][p] + W[p + 1] - W[i] + den * (T[j] - T[p]) + cost[p + 1][j]
                for p in range(i, j)
            )
    return Q(cost[0][n], den)


class Policy:
    """A frame begins with an optional nonempty batch of the specified weight."""

    def __init__(self, b, words, log):
        self.b, self.words, self.log = b, words, log
        self.depth = self.n = self.elapsed = 0
        self.weight = None
        self.base_ready = False
        self.held = ()
        self.files = []
        self.weights = []
        self.cost = 0

    def begin(self, value):
        N = CASES[self.b][1]
        if self.depth == 0:
            self.base = min(self.n, N) if self.base_ready else 0
            self.stretch = max(0, self.n - N)
            self.log["extended"] += self.stretch > 0
            self.log["special"] += not self.base_ready
            self.mult = {((), 0 if self.base_ready else 3): Q(1)}
            self.node = self.words[self.b, self.base][value]
            self.seq, self.held = (), ()
        else:
            mode, children = self.node
            t = Q(self.elapsed) / self.weight
            phase = int(mode == "l" and t >= self.time)
            self.log["cut_after_join"] += phase
            self.log["cut_before_join"] += mode == "l" and phase == 0
            left = self.time if phase else Q(0)
            right = self.time if mode == "l" and not phase else self.deadline
            assert left <= t < right
            ratio = (t - left) / (right - left)
            m = Counter()
            for (times, _), fraction, segments in self.vertices:
                for piece, (clock, charge) in zip((1 - ratio, ratio), segments[phase]):
                    if piece:
                        m[times + (clock,), charge] += fraction * piece
            assert sum(m.values()) == 1
            self.mult = m
            self.node = children[2 * phase + value]
            self.held = next_files(self.held, mode, phase)
        if self.held and not self.held[-1]:
            self.files[-1] |= self.last
        else:
            self.files.append(self.last)
        self.held = append(self.held, value)
        self.seq += (value,)
        kind = self.node[0]
        self.vertices = [
            (v, f, plan(self.b, self.base, self.seq, self.held, kind, v))
            for v, f in self.mult.items()
        ]
        self.deadline = sum(f * rows[-1][-1][0] for v, f, rows in self.vertices) + self.stretch
        self.time = (
            sum(f * rows[0][-1][0] for v, f, rows in self.vertices) if kind == "l" else 0
        )
        self.log[kind] += 1
        self.depth += 1
        self.elapsed = 0

    def tick(self, new):
        before = set(self.files)
        if new is not None:
            assert self.depth < self.b
            self.weights.append(new)
            self.last = 1 << (len(self.weights) - 1)
            if new and self.weight is None:
                self.weight = new
            if self.n >= 2:
                self.begin(int(bool(new)))
            elif new or not self.n:
                self.files = [2 * self.last - 1]
                self.depth = 0
            else:
                self.depth += 1
                self.elapsed = 0
                self.files[1:] = [sum(self.files[1:]) | self.last]
            self.n += bool(new)
        if self.depth:
            self.elapsed += 1
            t = Q(self.elapsed) / self.weight
            if self.n >= 2:
                if self.node[0] == "n" or (self.node[0] == "l" and t >= self.time):
                    self.files[1:] = [sum(self.files[1:])]
                due = self.deadline
            else:
                due = Q(1)
            if t >= due:
                self.log["ties"] += int(t == due)
                self.log["positive_rounds"] += int(self.n >= 2)
                self.files = [2 * self.last - 1]
                self.depth = 0
                self.base_ready = self.n >= 2
        union = 0
        for f in self.files:
            assert f > 0 and not f & union
            union |= f
            if f not in before:
                self.cost += sum(w for i, w in enumerate(self.weights) if f & (1 << i))
        assert union == (1 << len(self.weights)) - 1
        assert (self.depth == 0) == (len(self.files) <= 1)
        self.cost += len(self.files)


def exercise():
    words = {(b, n): parse(b, iter(s)) for (b, n), s in read().items()}
    rng = Random(534089)
    counts = Counter()
    for b, (factor, _, _) in CASES.items():
        for trial in range(120):
            # Small, large and fractional common scales. The first positive
            # weight need not be the largest or smallest.
            spread = Q(1) if trial % 2 else Q("1.7754") / factor
            scale = rng.choice([Q(1, 3), Q(1), Q(2), Q(5, 2), Q(7), Q(16)])
            policy = Policy(b, words, counts)
            waits = []
            for t in range(220):
                value = None
                if len(waits) < 22 and policy.depth < b and rng.randrange(4):
                    value = rng.choice([Q(0), scale, scale * spread, scale * (1 + spread) / 2])
                    waits.append(0)
                    counts["batches"] += 1
                    counts["zero"] += int(not value)
                if waits:
                    waits[-1] += 1
                policy.tick(value)
                counts["frames"] += 1
                if t in (1, 13, 39, 128, 219):
                    bound = factor * spread * offline(policy.weights, waits)
                    assert policy.cost <= bound, (b, trial, t, policy.cost, bound)
                    counts["comparisons"] += 1
            counts["streams"] += 1
    assert all(
        counts[k]
        for k in ("s", "n", "l", "w", "extended", "cut_after_join", "cut_before_join", "ties")
    )
    print(dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    exercise()
