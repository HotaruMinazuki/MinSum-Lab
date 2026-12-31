"""Small integer layouts for the equal-positive batch lower bound.

The group size here is two. We exercise both rent and buy regardless of
their optimality, and pack every positive batch one actual unit at a time.
Integers encode sets of physical row ids. Each leaf inserts one zero row.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random

from .pascal import layers, retain
from .model import union


class TestPath:
    def __init__(self, k, st, rng, digest):
        self.k = k
        self.st, self.rng, self.digest = st, rng, digest
        self.pos = self.zero = self.top = self.actual = self.projected = 0
        self.budget = 0
        self.old = self.sample = frozenset()
        self.macros = []
        self.cost = 0

    def physical(self, now, positive):
        self.top += 1
        if positive:
            self.pos |= 1 << (self.top-1)
        else:
            self.zero |= 1 << (self.top-1)
        assert not any(g == 0 for g in now)
        now = frozenset(now)
        assert len(now) <= self.k
        assert union(now) == (1 << self.top)-1
        self.actual += sum((g & self.pos).bit_count() for g in now - self.old)
        self.old = now
        self.st["unit_steps" if positive else "zero_steps"] += 1

    def weight(self, rows):
        return (rows & self.pos).bit_count()

    def sample_end(self):
        # No extra slots and no deletion of zero rows on the return path.
        self.projected += sum(self.weight(g) for g in self.old - self.sample)
        self.sample = self.old
        assert self.projected <= self.actual
        assert set(self.macros) == set(self.old)
        self.st["samples"] += 1

    def packet(self, path, count, bought, buy, reset):
        d = len(path)
        parent = path[-1] if path else 0
        before = set(self.macros)
        rows_before = self.pos | self.zero
        assert before == set(self.sample)
        assert all(sum(bool(g & p) for g in before) == 1 for p in path)
        protected = {g for g in before if g & union(path)}
        others = before - protected
        h = union(others)
        anchor = next((g for g in protected if g & parent), 0)
        if d:
            assert len(protected) <= d-int(bought)
        if reset:
            assert parent and not bought
            protected.remove(anchor)
            anchor |= h
            protected.add(anchor)
            self.budget += self.weight(anchor)
            self.st["resets"] += 1
            h = 0
        if bought:
            if h and d < self.k:
                self.st["temporary"] += 1
            assert self.weight(h)*2 <= self.weight(parent)
            if d == self.k:
                assert not self.weight(h)
        elif d and d < self.k:
            assert self.weight(h)*2 <= count
            if h:
                self.st["carry_first"] += 1
        elif d == self.k:
            assert not h
        assert count > 0 and (d < self.k or count == 1)
        if buy:
            assert not bought and parent
            self.st["same_frame_purchase"] += 1
        leaf = d == self.k
        if leaf:
            assert bought != buy
            self.st["free_leaf" if bought else "rent_leaf"] += 1
        fresh = ((1 << count)-1) << self.top
        output = fresh | h
        final = set(protected)
        if buy:
            output |= anchor
            final.remove(anchor)
        final.add(output)
        assert len(final) <= self.k
        assert sum(s.bit_count() for s in final) == union(final).bit_count()
        assert union(final) == rows_before | fresh
        self.macros = sorted(final)
        self.cost += sum(self.weight(g) for g in final-before)
        # self.weight counts previous positives only until physical writes.
        self.cost += 0 if leaf else count
        self.budget += self.weight(output) + (0 if leaf else count)
        s = self.k-d
        if not leaf:
            self.budget += (count + (0 if bought else self.weight(h)))*layers(s, count)
            if bought:
                self.budget += self.weight(h)
        stack = []
        keep = set(protected)
        if bought and h and count > 1:
            keep.add(h)
        assert len(keep) <= d
        for i in range(1, count+1):
            row = 1 << self.top
            if i < count:
                cut = retain(s, i)
                file = union(stack[cut:]) | row
                if i == 1 and not bought:
                    file |= h
                stack[cut:] = [file]
                assert len(stack) <= s
                self.physical([*keep, *stack], True)
            else:
                self.physical(final, not leaf)
        assert self.actual <= self.budget
        self.sample_end()
        self.digest.update(f"{count},{d},{self.actual},{self.budget},{self.projected}\n".encode())
        assert self.cost == self.projected
        return fresh

    def subtree(self, path, bought):
        d = len(path)
        size = (8 * 24**(self.k-1-d)) if d < self.k else 1
        for i in range(self.rng.randint(2, 4)):
            reset = i > 0 and i % 2 == 0 and not bought
            price = size if i % 2 == 0 or d == self.k else 4*size
            buy = (not bought) and (d == self.k or bool(self.rng.getrandbits(1)))
            f = self.packet(path, price, bought, buy, reset)
            if d < self.k:
                self.subtree([*path, f], bought or buy)

    def run(self):
        root = self.packet([], 8 * 24**(self.k-1), False, False, False)
        self.subtree([root], False)
        assert self.projected <= self.actual <= self.budget
        self.st["trees"] += 1


def sampling_checks(st, digest):
    # No constraints on inter-frame reorganization beyond coverage.
    rng = Random(554180)
    for k, trial in product(range(2, 6), range(70)):
        old = sample = frozenset()
        actual = projected = pos = top = 0
        for step in range(9):
            leaf = step > 0 and rng.randrange(4) == 0
            for _ in range(1 if leaf else rng.randrange(1, 8)):
                if not leaf:
                    pos |= 1 << top
                top += 1
                all_rows = (1 << top)-1
                bag = list(old)
                rng.shuffle(bag)
                nxt = set(bag[:rng.randrange(k)])
                while len(nxt) < k-1 and rng.randrange(2):
                    nxt.add(rng.getrandbits(top) or 1)
                    if len(nxt) == all_rows:
                        break
                nxt.add((all_rows ^ union(nxt)) | rng.getrandbits(top))
                nxt.discard(0)
                assert len(nxt) <= k and union(nxt) == all_rows
                actual += sum((g & pos).bit_count() for g in nxt - old)
                old = frozenset(nxt)
                st["arbitrary_frames"] += 1
                if sum(g.bit_count() for g in nxt) > top:
                    st["overlaps"] += 1
            projected += sum((g & pos).bit_count() for g in old - sample)
            sample = old
            assert projected <= actual
            st["arbitrary_samples"] += 1
            digest.update(f"{trial},{top},{projected},{actual}\n".encode())


def touched_checks(st):
    # Split the principal into three separately billable units. The old
    # unretired unit must be in a file disjoint from all later arrivals.
    for parts in product(range(1, 5), repeat=3):
        cost = paid = kept = triggered = 0
        for t in range(1, 5):
            paid += parts.count(t)
            if all(i <= t for i in parts):
                triggered = 1
            else:
                assert any(i > t for i in parts)
                kept += 1
                cost += 1
            assert cost+3*triggered <= paid+kept
            st["split_frames"] += 1


def run():
    stats, rng, digest = Counter(), Random(1120457), sha256()
    sampling_checks(stats, digest)
    touched_checks(stats)
    for k, trials in ((2, 20), (3, 14)):
        for _ in range(trials):
            TestPath(k, stats, rng, digest).run()
    assert min(stats[t] for t in ("temporary", "carry_first", "resets",
                                 "same_frame_purchase", "zero_steps", "free_leaf",
                                 "rent_leaf", "overlaps")) > 0
    return dict(counts=dict(stats), digest=digest.hexdigest())


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    data = run()
    file = Path(__file__).with_name("logs")/"expansion.json"
    if args.save:
        file.write_text(json.dumps(data, indent=2, sort_keys=True)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(file.read_text("utf8"))
    print(data)


if __name__ == "__main__":
    main()
