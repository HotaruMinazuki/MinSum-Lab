"""Check type registration, transfer and witness selection on small inputs."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json
from random import Random
from sim.general_products import (
    Type,
    ROOT,
    profiles,
    witnesses,
    vectors,
    size,
    compress,
    Allocation,
)


def join(files):
    u = 0
    for file in files:
        u |= file
    return u


def check_signatures(c):
    # 2 records in batch one, 1 more in batch two. Before, after and
    # after a hidden subset of the first batch ceases to have value.
    K = 2
    initial = [0, 4, 4, 4]
    before = [0, 4, 4, 4, 5, 5, 5, 8]
    after = [0, 4, 0, 4, 5, 5, 5, 5]
    budgets = [4, 9]
    seen = set()
    reports = []
    for n, table in enumerate((initial, before, after)):
        for i in range(len(table)):
            for j in range(len(table)):
                assert max(table[i], table[j]) <= table[i | j] <= table[i] + table[j]
        if n:
            assert all(z >= table[i] for i, z in enumerate(reports[-1][0]))
        batches = [3, 4][: min(n + 1, 2)]
        now = witnesses(batches, budgets[: len(batches)], K, table, 3)
        assert seen <= now.keys()
        newtypes = set(now) - seen
        if n == 2:
            assert newtypes
        for t, files in now.items():
            if not t.prices:
                continue
            assert profiles(batches[: t.prices[-1][0]], files) == t.profile
            assert t.parent() in now
            if t in newtypes:
                for a in range(1, len(batches) + 1):
                    values = [t.pattern(a, z) for z in range(8)]
                    want = t.profile[a - 1] if a <= len(t.profile) else {0}
                    assert set(values) == want
                    for z, p in enumerate(values):
                        assert p % (1 << (len(files) - 1)) == t.parent().pattern(a, z)
                        c["frozen_memberships"] += 1
                c["new_types"] += 1
        seen = set(now)
        reports.append((table, now))

    # Enumerate all original three-frame schedules with one new file per
    # frame. The last frame may also retain its input layout.
    for a, b, d in product([3], range(4, 8), range(8)):
        t = ROOT
        seq = []
        charge = money = Q(0)
        for j, file in enumerate([a, b, d]):
            if not file:
                continue
            table, available = reports[j]
            price = table[file]
            count = min(2, 1 + j)
            budget = budgets[count - 1]
            bucket = max(1, (price * K + budget - 1) // budget)
            charge += Q(bucket * budget, K)
            money += price
            seq.append(file)
            t = Type(t.prices + ((count, bucket),), profiles([3, 4][:count], seq))
            assert t in available
            assert charge - money <= Q(len(seq) * budgets[-1], K)
            # Every retained subfamily has exactly the same whole-batch
            # coverage predicate on the coordinate as on the real records.
            for mask in range(1 << len(seq)):
                live = join(f for j, f in enumerate(seq) if mask >> j & 1)
                for k, batch in enumerate([3, 4][:count]):
                    assert (batch & live == batch) == all(
                        t.pattern(k + 1, z) & mask for z in range(8)
                    )
                    c["offline_cover_tests"] += 1
    return reports[-1][1]


def test_product(c, registered, rng):
    # Exhaustive two-coordinate combinations, a third coordinate reserved.
    grid = list(vectors(3, 4, 2))
    assert len(grid) == 37
    for i, j in combinations(range(3), 2):
        assert {(v[i], v[j]) for v in grid} == set(product(range(4), repeat=2))
    examples = [t for t in registered if len(t.prices) == 2 and len(t.profile) == 2]
    for _ in range(65):
        p, q = rng.sample(examples, 2)
        t = [p, q]
        a, b = rng.sample(range(3), 2)
        for i, batch in enumerate([3, 4]):
            masks = [(p.pattern(i + 1, v[a]), q.pattern(i + 1, v[b])) for v in grid]
            for x, y in product(range(4), repeat=2):
                actual = all(u & x or v & y for u, v in masks)
                forced = any(
                    all(s & choice for s in ty.profile[i]) for ty, choice in zip(t, (x, y))
                )
                assert actual == forced
                real = join(
                    f
                    for ty, choice in zip(t, (x, y))
                    for j, f in enumerate(registered[ty])
                    if choice >> j & 1
                )
                assert not actual or real & batch == batch
                c["online_cover_tests"] += 1
    # Why allowing every combination of the used coordinates matters.
    assert (1, 1, 1) not in grid
    assert all(any(v[j] != 1 for j in range(3)) for v in grid)


def choices(c, catalog, rng):
    types = sorted(
        (t for t in catalog if len(t.prices) == 1 and t.profile[0] == {0, 1}),
        key=lambda t: t.prices,
    )
    assert types
    root = types[0]
    children = sorted(
        (t for t in catalog if t.prices and t.parent() == root),
        key=lambda t: (t.prices, tuple(tuple(sorted(x)) for x in t.profile)),
    )
    assert len(children) >= 5
    # A proper-prefix copy is now touched. The deterministic allocation
    # avoids it, independent of which child arrives next.
    pool = Allocation(9, 2)
    first = pool.advance(root)
    fixed = first[:2]
    for i in fixed:
        pool.touch(i, catalog)
    for t in children[:5]:
        selected = pool.advance(t)
        assert all(i not in fixed for i in selected)
        for i in fixed:
            assert pool.labels[i] == root
            assert pool.touch(i, catalog) == catalog[root]
            c["fixed_realizations"] += 1
    assert not pool.collisions

    # On a single random draw the actual conflict probability is exactly
    # a hypergeometric tail. Exhaust every subset, including many touches.
    for n in range(2, 11):
        for seen in range(n + 1):
            for sample in range(1, n + 1):
                selections = list(combinations(range(n), sample))
                hits = sum(any(x < seen for x in s) for s in selections)
                assert Q(hits, len(selections)) <= Q(sample * seen, n)
                c["collision_bounds"] += 1
    # Same allocation against different choices of the online action.
    for _ in range(128):
        seed = rng.getrandbits(64)
        p1 = Allocation(9, 2, Random(seed))
        p2 = Allocation(9, 2, Random(seed))
        ids = p1.advance(root)
        assert ids == p2.advance(root)
        p1.touch(ids[0], catalog)
        p2.touch(ids[-1], catalog)
        for t in children[:5]:
            assert p1.advance(t) == p2.advance(t)
            c["oblivious_draws"] += 1
        c["fallback_examples"] += int(bool(p1.collisions))
        if p1.collisions:
            try:
                p1.touch(ids[0], catalog)
            except ValueError:
                pass
            else:
                raise AssertionError("no fallback")
    assert c["fallback_examples"]


def prices(c, rng):
    for _ in range(800):
        m = rng.randint(1, 6)
        budgets = sorted(rng.choices([0, 1, 2, 6, 17, 64, 130], k=m))
        K = rng.randint(1, 8)
        items = [
            (j, j + 1, rng.randint(1, m), rng.randint(1, K)) for j in range(rng.randint(1, 35))
        ]
        old = [i for i in range(1, m + 1) if rng.randrange(5) == 0]
        new, whole = compress(items, old, K, budgets)
        assert len(new) <= m * K
        assert set(old) <= whole
        assert all(a in new or a[2] in whole for a in items)

        def cost(sets, heads):
            return sum(Q(budgets[i - 1] * v, K) for _, _, i, v in sets) + sum(
                budgets[i - 1] for i in heads
            )

        assert cost(new, whole) <= cost(items, old)
        c["prefix_substitutions"] += 1

    for m in (1, 2, 3):
        for K in (1, 3, 8):
            for rho in (None, Q(1, 3), Q(1, 50)):
                b = size(m, K, rho)
                assert b.records >= m and b.reports >= m and b.branching > b.types
                if rho is None:
                    assert b.branching - b.types > b.touches
                else:
                    assert Q(b.types * b.touches, b.branching - b.types) <= rho
                assert b.error == m * Q(2 * m - 1, K) + m * (rho or 0)
                c["size_checks"] += 1


def run():
    c = Counter()
    rng = Random(2307099)
    catalog = check_signatures(c)
    test_product(c, catalog, rng)
    choices(c, catalog, rng)
    prices(c, rng)
    return dict(c)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    out = run()
    print(json.dumps(out, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == out
