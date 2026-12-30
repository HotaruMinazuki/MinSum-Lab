"""Deterministic static release batching. Input weights can be exact rationals."""
from fractions import Fraction
from itertools import permutations, product
from random import Random


class StaticRollup:
    def __init__(self, weights):
        self.weights = tuple(weights)
        if any(x < 0 for x in self.weights):
            raise ValueError("nonnegative weights required")
        self.order = sorted(range(len(weights)), key=lambda i: (self.weights[i], i))
        self.released = set()
        self.bundle = {i for i in self.order if not self.weights[i]}
        self.M = self.last = self.writes = 0

    def physical(self):
        files = {frozenset((i,)) for i in self.order if i not in self.bundle}
        if self.bundle:
            files.add(frozenset(self.bundle))
        return files

    def advance(self, indices):
        """Release zero or more indices; repeated notifications have no effect."""
        for i in indices:
            if not 0 <= i < len(self.weights):
                raise ValueError("invalid index")
            if i not in self.released:
                self.released.add(i)
                self.M += self.weights[i]
        if self.M <= 0 or self.M < 2 * self.last:
            return
        selected, budget = set(self.released), self.M
        for i in self.order:
            if i in self.released:
                continue
            if self.weights[i] > budget:
                break
            budget -= self.weights[i]
            selected.add(i)
        assert self.bundle <= selected
        if selected != self.bundle and len(selected) >= 2:
            self.writes += sum(self.weights[i] for i in selected)
        self.bundle, self.last = selected, self.M


def check(weights, groups):
    obs = StaticRollup(weights)
    prev, spent, issued = {frozenset((i,)) for i in obs.order}, 0, set()
    count = 0
    for g in [(), *groups]:
        obs.advance(g)
        issued.update(g)
        now = obs.physical()
        spent += sum(weights[i] for file in now - prev for i in file)
        assert set().union(*now) == set(obs.order)
        assert sum(map(len, now)) == len(weights)
        assert all(any(before <= after for after in now) for before in prev)
        assert len(now) <= 1 + len(weights) - len(issued)
        assert spent == obs.writes <= 4 * sum(weights[i] for i in issued)
        prev, count = now, count + 1
    return count


def main():
    traces = prefixes = 0
    for n in range(6):
        for weights in product((0, 1, 2, 7), repeat=n):
            for order in permutations(range(n)):
                prefixes += check(weights, [[i] for i in order])
                traces += 1
    print("all single-release traces on {0,1,2,7}, n<=5:", traces, "prefixes:", prefixes)
    rng = Random(20261230)
    prefixes = 0
    for _ in range(2000):
        n = rng.randrange(1, 40)
        weights = [Fraction(rng.randrange(15), 1 << rng.randrange(12)) for _ in range(n)]
        groups = [[] for _ in range(rng.randrange(1, 12))]
        for i in range(n):
            rng.choice(groups).append(i)
        prefixes += check(weights, groups)
    print("random rational batch releases, seed 20261230:", 2000, "prefixes:", prefixes)
    print("OK")


if __name__ == "__main__":
    main()
