"""Online policies. Only GreedyDual uses the k-component build-only objective."""
from __future__ import annotations

from .model import amount, union, validate_k
from .deadline import Deadline


class Binary:
    """Bentley–Saxe treating one nonempty *batch* as one counter increment."""
    def __init__(self):
        self.count = 0

    def step(self, t, batch, cover, weight):
        if batch == 0:
            return cover
        self.count += 1
        merges = (self.count & -self.count).bit_length() - 1
        cut = len(cover) - merges
        return (*cover[:cut], batch | union(cover[cut:]))


class AdaptiveBinary:
    """Fig. 3 exactly. The tick clock advances also for empty batches."""
    def step(self, t, batch, cover, weight):
        current = (*cover, batch) if batch else cover
        threshold = t & -t
        small = [s for s in current if weight(s) <= threshold]
        if len(small) <= 1:
            return current
        selected = set(small)
        return (*(s for s in current if s not in selected), union(small))


class GreedyDual:
    """Fig. 8 + §3.3 transformation. Objective is build cost with cap k."""
    lift = True
    keep_suffix = True

    def __init__(self, k):
        validate_k(k)
        if k is None:
            raise ValueError("Greedy-Dual requires a capacity")
        self.k, self.credit = k, []

    def step(self, t, batch, cover, weight):
        if not batch:
            return cover
        if len(cover) < self.k:
            self.credit.append(0)
            return (*cover, batch)
        deficits = [weight(s) - c for s, c in zip(cover, self.credit, strict=True)]
        delta = max(0, min(deficits))
        cut = next(i for i, d in enumerate(deficits) if d <= delta)
        self.credit = [c + delta for c in self.credit[:cut]] + [0]
        return (*cover[:cut], batch | union(cover[cut:]))


class NeverMerge:
    def step(self, t, batch, cover, weight):
        return (*cover, batch) if batch else cover


class FullMerge:
    def step(self, t, batch, cover, weight):
        s = batch | union(cover)
        return (s,) if s else ()


class PooledRent:
    """Experimental full-merge trigger; disproved as a constant guarantee.

    Spend each excess query unit only once. The projected extra cost of
    keeping the current state for this query is included BEFORE acting.
    """
    def __init__(self, threshold=1):
        self.balance = 0
        self.threshold = amount(threshold)

    def step(self, t, batch, cover, weight):
        current = (*cover, batch) if batch else cover
        if len(current) <= 1:
            return current
        joint = union(current)
        marginal = weight(joint) - weight(batch)
        if self.balance + len(current) - 1 >= self.threshold * marginal:
            self.balance = 0
            return (joint,)
        self.balance += len(current) - 1
        return current


class MatureRent:
    """Experimental component-local rent. No claimed competitive ratio.

    Mature components whose age pays for rebuilding can merge with each
    other, or with a new batch at no additional cost for that batch.
    """
    def __init__(self, threshold=1):
        self.born = {}
        self.threshold = amount(threshold)

    def step(self, t, batch, cover, weight):
        mature = {s for s in cover if t - self.born[s] + 1 >= self.threshold * weight(s)}
        if len(mature) + bool(batch) >= 2:
            chosen = batch | union(mature)
            for s in mature:
                del self.born[s]
            self.born[chosen] = t
            return (*(s for s in cover if s not in mature), chosen)
        if batch:
            self.born[batch] = t
            return (*cover, batch)
        return cover


class AllMature:
    """Candidate variant: the arriving batch also has to mature."""
    def __init__(self, threshold=1):
        self.born = {}
        self.threshold = amount(threshold)

    def step(self, t, batch, cover, weight):
        current = (*cover, batch) if batch else cover
        if batch:
            self.born[batch] = t
        chosen = {s for s in current if t - self.born[s] + 1 >= self.threshold * weight(s)}
        if len(chosen) < 2:
            return current
        merged = union(chosen)
        for s in chosen:
            del self.born[s]
        self.born[merged] = t
        return (*(s for s in current if s not in chosen), merged)


POLICIES = {
    "deadline": Deadline,
    "adaptive": AdaptiveBinary,
    "binary": Binary,
    "full": FullMerge,
    "never": NeverMerge,
    "pooled": PooledRent,
    "mature": MatureRent,
    "all_mature": AllMature,
}
