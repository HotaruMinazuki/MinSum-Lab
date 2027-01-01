"""Weight bucketing and deterministic tracking for research/BATCH_SIZE.md."""

from fractions import Fraction as Q
from math import ceil


def budget(m, eps, randomized):
    if m < 1 or eps <= 0:
        raise ValueError("positive number of batches and tolerance required")
    e = Q(eps)
    q = 2 * m - 1
    j = 1 << q
    r = max(2, ceil(9 * q * m / e))
    if randomized:
        k = ceil((3 * q * (m + 1) * m / e) ** 2 * j)
    else:
        k = ceil(18 * q * (m + 1) * m * j * r * r / e)
    k = max(k, r)
    return r, k, m * (1 + 2 * k * (1 + r * r))


def buckets(heads, r, k):
    """id -> (birth weight, public expiry, tombstone weight). Positive heads only."""
    if k < r or r < 2:
        raise ValueError("resolution")
    s = sum(Q(w) for w, t, b in heads.values())
    big = {}
    small = []
    for i, (w, t, b) in heads.items():
        if not 0 <= b <= w or not w:
            raise ValueError("bad head")
        if w * k > s:
            big[i] = (w, t, b)
        else:
            small.append((t, i))
    small.sort()
    groups = []

    def finish(batch):
        bins = {}
        for _, i in batch:
            w, _, b = heads[i]
            rho = Q(max(1, ceil(r * Q(b) / w)), r)
            bins.setdefault(rho, []).append(i)
        for rho, keys in bins.items():
            groups.append((batch[-1][0], rho, tuple(keys)))

    batch = []
    mass = 0
    for t, i in small:
        batch.append((t, i))
        mass += heads[i][0]
        if mass * r >= s:
            finish(batch)
            batch = []
            mass = 0
    if batch:
        finish(batch)
    return big, groups


class DeterministicGroup:
    """One public price class. Tokens have an implicit common birth weight."""

    def __init__(self, weights, k):
        self.weights = {i: Q(x) for i, x in weights.items()}
        self.unit = sum(self.weights.values()) / k
        self.slots = {0: (list(weights), list(range(k)))}
        self.loss = Q(0)
        self.retired = []
        self.steps = 0

    def mass(self, ids):
        return sum((self.weights[i] for i in ids), Q(0))

    def error(self):
        return self.loss + sum(
            abs(self.mass(a) - len(b) * self.unit) for a, b in self.slots.values()
        )

    def retire(self, dead):
        """Only current overwrites are supplied. Return which proxy IDs need successors."""
        drop = []
        for tag, (items, coins) in list(self.slots.items()):
            if not items:
                continue
            left = [i for i in items if i not in dead]
            n = ceil(len(coins) * self.mass(left) / self.mass(items))
            self.loss += abs(self.mass(items) - self.mass(left) - (len(coins) - n) * self.unit)
            self.slots[tag] = (left, coins[:n])
            drop.extend(coins[n:])
            if not n:
                del self.slots[tag]
        self.retired.append(tuple(drop))
        return drop

    def write(self, file):
        """Project a newly constructed file onto the real items in this group."""
        new = {}
        chosen = []
        for tag, (items, coins) in self.slots.items():
            yes = [j for j in coins if j in file]
            no = [j for j in coins if j not in file]
            target = self.mass(items) * len(yes) / len(coins)
            weight = 0
            j = 0
            while j < len(items) and weight < target:
                weight += self.weights[items[j]]
                j += 1
            if yes:
                new[2 * tag + 1] = (items[:j], yes)
                chosen.extend(items[:j])
            if no:
                new[2 * tag] = (items[j:], no)
        self.slots = new
        self.steps += 1
        return chosen
