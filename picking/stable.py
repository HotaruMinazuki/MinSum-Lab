"""Deterministic stable-range picker and an independent offline shortest path."""

from fractions import Fraction as Q
from functools import lru_cache


class Stable:
    """One pending file per label. 'legal' must be hereditary and accept the empty set."""

    def __init__(self, costs, legal):
        self.a, self.b, self.legal = {}, {}, legal
        for i, (f, h, c) in enumerate(costs):
            if f < 0 or h < 0 or c < h:
                raise ValueError("need f >= 0 and c >= h >= 0")
            self.a[i], self.b[i] = f + h, c - h
        if not legal(frozenset()):
            raise ValueError("empty set must be legal")
        self.z = {}

    def request(self, i):
        self.z[i] = 0
        victims = []
        while not self.legal(frozenset(self.z)):
            conflict = set(self.z)
            for j in sorted(self.z, reverse=True):
                if not self.legal(frozenset(conflict - {j})):
                    conflict.remove(j)
            victim = self._choice(sorted(conflict))
            victims.append(victim)
            del self.z[victim]
        return victims

    def _choice(self, C):
        for i in C:
            if not self.b[i]:
                return i
        t = {i: Q(self.a[i], self.b[i]) for i in C}
        j = max(C, key=t.get)
        # 1 + 1/m <= (|C|+T)/(1+T).
        if (len(C) - 1) * t[j] >= 1 + sum(t.values()):
            return j
        step = min(self.b[i] - self.z[i] for i in C)
        for i in C:
            self.z[i] += step
        return next(i for i in C if self.z[i] == self.b[i])


def optimum(trace, costs, legal):
    """Direct fees f,h,c. Terminal debt is paid. Return cost and one optimal action list."""

    @lru_cache(None)
    def actions(S):
        if legal(S):
            return ((S, 0, ()),)
        best = {}
        for i in sorted(S):
            for out, extra, more in actions(S - {i}):
                row = (costs[i][2] + extra, (i,) + more)
                if out not in best or row < best[out]:
                    best[out] = row
        return tuple((out, *value) for out, value in best.items())

    states = {frozenset(): (0, ())}
    for i in trace:
        f, h, _ = costs[i]
        after = {}
        for S, (price, history) in states.items():
            update = f + (h if i in S else 0)
            for out, comp, victims in actions(S | {i}):
                row = (price + update + comp, history + (victims,))
                if out not in after or row < after[out]:
                    after[out] = row
        states = after
    return min(
        (p + sum(costs[i][2] for i in S), hist + (tuple(sorted(S)),))
        for S, (p, hist) in states.items()
    )


def ranked(upper, lower, refined=False):
    """Restricted model, no TTL, marks or compensated sizes. Dicts map label to bytes."""
    order = sorted(upper)
    r = {i: Q(lower[i], upper[i]) for i in order}
    if not refined:
        return min(order, key=lambda i: (int(1024 * r[i]), i))
    # Wei et al., Algorithm 1, exact ratios and a 5% threshold.
    th = Q(1, 20)
    lim = min(r.values()) * (1 + th)
    scores = r.copy()
    for j, i in enumerate(order):
        if r[i] < lim:
            if j == len(order) - 1:
                return i
            scores[i] = th * r[i] - r[order[j + 1]]
    return min(order, key=lambda i: (scores[i], i))


def simulate(trace, costs, cap, policy):
    legal = lambda S: len(S) <= cap
    if policy == "opt":
        return optimum(trace, costs, legal)
    picker = Stable(costs, legal)
    S = set()
    paid = cursor = 0
    rows = []
    for i in trace:
        f, h, _ = costs[i]
        paid += f + (h if i in S else 0)
        S.add(i)
        victim = ()
        if policy == "stable":
            victim = tuple(picker.request(i))
        elif len(S) > cap:
            if policy in {"mor", "refined"}:
                victim = (
                    ranked(
                        {j: costs[j][0] for j in S},
                        {j: costs[j][2] for j in S},
                        policy == "refined",
                    ),
                )
            elif policy == "cursor":
                j = min(S, key=lambda x: (x - cursor) % len(costs))
                victim = (j,)
                cursor = j + 1
            else:
                raise ValueError(policy)
        for j in victim:
            S.remove(j)
            paid += costs[j][2]
        rows.append(victim)
    return paid + sum(costs[i][2] for i in S), tuple(rows) + (tuple(sorted(S)),)
