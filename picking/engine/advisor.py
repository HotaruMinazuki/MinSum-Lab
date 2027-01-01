"""Independent payload replay. Only the current key band is given to a policy."""

from collections import deque
from fractions import Fraction as Q

from ..guard import Priority, Reserve

WIDTH = 4
BETA = Q(9, 8)


class Advisor:
    """Simulate four causal policies. Break ties in favor of static priority."""

    def __init__(self, sizes, k):
        self.b = [x - WIDTH for x in sizes]
        self.k = k
        self.costs = [0] * 4
        self.states = [set() for _ in self.costs]
        self.recent = deque(maxlen=16)
        self.last = [0] * len(sizes)
        self.tick = 0
        self.cursor = 0

    def observe(self, i):
        self.tick += 1
        self.last[i] = self.tick
        self.recent.append(i)
        for mode, S in enumerate(self.states):
            self.costs[mode] += 2 * WIDTH + (0 if i in S else self.b[i])
            S.add(i)
            if len(S) <= self.k:
                continue
            if mode == 0:
                v = min(S, key=lambda j: (self.b[j], j))
            elif mode == 1:
                v = min(S, key=lambda j: (j - self.cursor) % len(self.b))
                self.cursor = v + 1
            elif mode == 2:
                v = min(
                    S,
                    key=lambda j: (self.b[j] * (1 + self.recent.count(j)), self.b[j], j),
                )
            else:
                v = min(S, key=lambda j: self.last[j])
            S.remove(v)
        return self.states[0], self.states[self.costs.index(min(self.costs))]


def replay(sizes, k, trace, mode):
    costs = [(WIDTH, WIDTH, x) for x in sizes]
    order = sorted(range(len(sizes)), key=lambda j: (sizes[j], j))
    reserve = Reserve(costs, lambda S: len(S) <= k, BETA)
    guarded = Priority(costs, k, BETA, order)
    advisor = Advisor(sizes, k)
    actual = set()
    price = 0
    victims, fractions = [], []
    for i in trace:
        price += WIDTH + (WIDTH if i in actual else 0)
        actual.add(i)
        baseline, leader = advisor.observe(i)
        if mode == "guard":
            action = guarded.request(i)
        elif mode == "adapt":
            proposal = sorted(actual, key=lambda j: (j in leader, sizes[j], j))
            action = reserve.request(i, baseline, proposal)
        else:
            raise ValueError(mode)
        for v in action:
            actual.remove(v)
            price += sizes[v]
        victims.append(action[0] if action else -1)
        total = price + sum(sizes[j] for j in actual)
        ratio = Q(total, advisor.costs[0])
        assert ratio <= BETA
        fractions.append(ratio)
    return victims, total, max(fractions), reserve.vetoes
