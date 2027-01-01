"""Worst-endpoint byte accounting. Select using a causal adviser only."""

from .advisor import Advisor

F = (5650, 5680)
H = (5510, 5540)
DEN = 100
NUM = {"meter": 105, "tight": 101, "steady": 105}


def low(n):
    return 1048 * n + 1300


def high(n):
    return 1048 * n + 1450


class Filter:
    def __init__(self, sizes, k, policy):
        self.n = tuple(sizes)
        if not (1 <= k < len(sizes) and 40 <= min(sizes) <= max(sizes) <= 256):
            raise ValueError("outside price range")
        self.k = k
        self.S = set()
        self.policy = policy
        self.adviser = Advisor(sizes, k)
        self.num = b = NUM[policy]
        self.V = b * (F[0] + H[0]) - DEN * F[1]
        self.U = [DEN * high(n) for n in sizes]
        self.Z = [b * low(n) for n in sizes]
        assert b * F[0] >= DEN * F[1] and b * H[0] >= DEN * H[1]
        assert all(z >= u >= self.V >= DEN * H[1] for u, z in zip(self.U, self.Z))
        self.X = self.M = 0
        self.vetoes = self.changes = self.attempts = 0
        self.min_slack = None

    def step(self, x):
        S = self.S
        start = self.adviser.states[0] | {x}
        self.X += F[1] + H[1] * (x in S)
        self.M += F[0] + H[0] * (x in self.adviser.states[0])
        S.add(x)
        base, leader = self.adviser.observe(x)
        ref = next(iter(start - base), -1)
        if ref != -1:
            self.M += low(self.n[ref])
        costs = self.adviser.costs
        if self.policy == "steady" and costs[0] - min(costs) < 5 * max(self.n):
            leader = base
        pick = -1
        if len(S) > self.k:
            choices = sorted(S, key=lambda j: (j in leader, self.n[j], j))
            self.attempts += choices[0] in base
            for v in choices:
                if self.slack(S - {v}, base, self.X + high(self.n[v])) >= 0:
                    pick = v
                    S.remove(v)
                    self.X += high(self.n[v])
                    self.changes += v in base
                    break
                self.vetoes += 1
            assert pick != -1
        remaining = self.slack(S, base, self.X)
        assert remaining >= 0 and len(S) == len(base)
        if self.min_slack is None or remaining < self.min_slack:
            self.min_slack = remaining
        return pick, ref

    def slack(self, held, base, X):
        reserve = sum(self.U[i] for i in held - base) - self.V * len(base - held)
        return self.num * self.M - DEN * X - reserve
