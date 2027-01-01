"""Shared-record row identities and rational checks for singleton_tree.md."""

from collections import Counter
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import json


def merged(items):
    out = 0
    for x in items:
        out |= x
    return out


def price(S, A, B):
    return 1 + int((S & A) == A) if B & S else int(bool(S & A))


def laws(k, c):
    A = (1 << k) - 1
    B = 1 << k
    for S in range(2 * B):
        if not S & B:
            assert price(S, A, B) == int(bool(S & A))
        for j in range(k):
            nxt = (A ^ (1 << j)) | B
            assert int(bool(nxt & S)) <= price(S, A, B)
            c["drops"] += 1
        for T in range(2 * B):
            v = price(S | T, A, B)
            a, b = price(S, A, B), price(T, A, B)
            assert max(a, b) <= v <= a + b
            c["pairs"] += 1


def activate(rows, G, c):
    k = len(rows[0])
    assert all(len(set(row)) == k for row in rows)
    cols = [merged(col) for col in zip(*rows, strict=True)]
    active = merged(cols)
    assert active.bit_count() == sum(col.bit_count() for col in cols)
    c["shared_tables"] += int(active.bit_count() < k * len(rows))
    hits = 0
    for deleted in cols:
        retained = active ^ deleted
        for row in rows:
            A = merged(row)
            missing = A & ~G
            assert (A & retained).bit_count() == k - 1
            if not missing:
                c["upgrades"] += 1
            elif missing & retained:
                c["misses"] += 1
            else:
                assert missing.bit_count() == 1
                hits += 1
                c["hits"] += 1
    assert hits == sum((merged(row) & ~G).bit_count() == 1 for row in rows)
    assert hits <= len(rows)
    c["guesses"] += 1


def exercise(k, c):
    # Compose two levels. Reuse a single parent record in both rows, then
    # use a common deleted column across all rows in each child table.
    leaves = [tuple(1 << (i * k + j) for j in range(k)) for i in range(4)]
    B = 1 << (4 * k)
    C = 2 * B
    R = 4 * B

    def keep(row, d, b):
        return tuple(x for i, x in enumerate(row) if i != d) + (b,)

    for d in product(range(k), repeat=4):
        tables = [
            keep(row, j, B if i < 2 else C)
            for i, (row, j) in enumerate(zip(leaves, d, strict=True))
        ]
        for left, right in product(range(k), repeat=2):
            rows = [keep(row, left if i < 2 else right, R) for i, row in enumerate(tables)]
            active = merged(merged(row) for row in rows)
            for row in tables:
                assert (merged(row) & active).bit_count() == k - 1
            c["joint_reveals"] += 1
            if not any(d) or k == 2:
                G = active
                while True:
                    activate(rows, G, c)
                    if G == 0:
                        break
                    G = (G - 1) & active
            else:
                activate(rows, B | C, c)
    for child in (tables[:2], tables[2:]):
        mask = merged(merged(row) for row in child)
        G = mask
        while True:
            activate(child, G, c)
            if G == 0:
                break
            G = (G - 1) & mask
    for a in range(1, 10):
        for t in range(1, a + 1):
            # t rows of an a-row child sharing one physical file.
            assert sum(Q(1, a) for _ in range(t)) <= 1
            c["read_splits"] += 1


def run():
    c = Counter()
    for k in range(2, 8):
        laws(k, c)
    for k in (2, 3, 4):
        exercise(k, c)
    bounds = {}
    for k in (2, 10, 100, 1000, 10000):
        h = k * k
        F = k
        bound = (k + h + h * (1 - Q(1, k))) / (k + h + Q(h + 1, F))
        assert bound == Q(2 * k**3, k**3 + 2 * k**2 + 1)
        assert 2 - Q(4, k) < bound < 2
        bounds[str(k)] = str(bound)
    return dict(checks=dict(c), bounds=bounds)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == data
