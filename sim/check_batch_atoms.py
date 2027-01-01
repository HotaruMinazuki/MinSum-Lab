"""Finite checks of large-batch compression, including adaptive hidden samples."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from random import Random
from pathlib import Path
import json

from sim.batch_atoms import DeterministicGroup, buckets, budget


def deterministic(rng, out):
    for trial in range(165):
        r = 2 + trial % 6
        k = r + trial % 11
        heads = {}
        for i in range(40 + trial % 79):
            w = rng.randint(1, 27) if i > 0 or trial % 2 else 300
            heads[i] = (w, rng.choice([1, 1, 2, 3, 7, 11, 91]), rng.randint(0, w))
        s = sum(w for w, t, b in heads.values())
        heavy, groups = buckets(heads, r, k)
        assert len(heavy) <= k and len(groups) <= r * r
        assert set(heavy) | {i for t, rho, ids in groups for i in ids} == set(heads)
        for day in range(13):
            excess = 0
            for expiry, rho, ids in groups:
                for i in ids:
                    w, t, b = heads[i]
                    surplus = w * (1 if day < expiry else rho) - (w if day < t else b)
                    assert surplus >= 0
                    excess += surplus
            assert r * excess <= 3 * s
            out["price_slices"] += 1
        for expiry, rho, ids in groups:
            g = DeterministicGroup({i: heads[i][0] for i in ids}, k)
            vfiles = []
            files = []
            live = set(ids)
            coins = set(range(k))
            acc = Q(0)
            for j in range(6):
                gone = {i for i in sorted(live) if j and rng.randrange(4) == 0}
                live -= gone
                acc += Q(2 * s * len(g.slots), k)
                retired = g.retire(gone)
                assert set(retired) <= coins
                coins -= set(retired)
                assert g.error() <= acc
                if j == 0 or j == 5:
                    mask = coins.copy()
                else:
                    mask = {z for z in sorted(coins) if rng.randrange(2)}
                acc += Q(2 * s * len(g.slots), k)
                mapped = set(g.write(mask))
                assert mapped <= live
                vfiles.append(mask)
                files.append(mapped)
                if j > 0 and j % 2 == 1:
                    # Remove a virtual file if its active responsibility is redundant.
                    if coins <= set.union(*vfiles[1:]):
                        del vfiles[0]
                        del files[0]
                        out["removed_files"] += 1
                assert live <= set.union(*files)
                assert abs(g.mass(mapped) - g.unit * len(mask)) <= g.error() <= acc
                for items, tokens in g.slots.values():
                    assert tokens
                    for f, vf in zip(files, vfiles):
                        assert all((i in f) == (tokens[0] in vf) for i in items)
                        assert all((j in vf) == (tokens[0] in vf) for j in tokens)
                out["group_updates"] += 1
            assert sum(map(len, g.retired)) + len(coins) == k
            out["small_groups"] += 1


def sampled(out):
    # K opaque IDs, no actor can query the underlying identity. Membership of
    # the second file depends on which IDs died at the first update.
    weights = (1, 2, 3, 4)
    s = sum(weights)
    k = 4
    token = Q(s, k)
    total = s**k
    for death in product(range(3), repeat=4):
        if len(set(death)) < 3:
            continue
        before = defaultdict(Counter)
        probs = 0
        for sample in product(range(4), repeat=k):
            mass = prod(weights[i] for i in sample)
            probs += mass
            tags = {0: tuple(range(k))}
            actual = {0: Q(s)}
            detached = Q(0)
            dev = Q(0)
            seen = ()
            live_weight = s
            for j in range(2):
                # Split in a way that is deterministic given public history.
                take = {
                    i for i in range(k) if (i + sum((z + 1) ** 2 for z in seen)) >> (1 - j) & 1
                }
                new = {}
                newp = {}
                for z, ids in tags.items():
                    for b in (0, 1):
                        a = tuple(i for i in ids if (i in take) == b)
                        if a:
                            new[2 * z + b] = a
                            newp[2 * z + b] = actual[z] * len(a) / len(ids)
                next_weight = sum(w for i, w in enumerate(weights) if death[i] > j)
                p = Q(next_weight, live_weight)
                detached *= p
                tags = {}
                actual = {}
                died = []
                for z, ids in new.items():
                    a = tuple(i for i in ids if death[sample[i]] > j)
                    before[(j, seen, z, len(ids), p)][len(a)] += mass
                    dev += abs(len(a) - p * len(ids)) * token
                    died.extend(i for i in ids if i not in a)
                    if a:
                        tags[z] = a
                        actual[z] = p * newp[z]
                    else:
                        detached += p * newp[z]
                seen = tuple(sorted(died))
                live_weight = next_weight
                assert sum(actual.values()) + detached == live_weight
                assert (
                    detached + sum(abs(actual[z] - len(ids) * token) for z, ids in tags.items())
                    <= dev
                )
                if detached:
                    out["orphan_events"] += 1
                out["sample_updates"] += 1
        assert probs == total
        for (j, seen, z, leng, p), counts in before.items():
            for h in range(leng + 1):
                assert Q(counts[h], sum(counts.values())) == comb(leng, h) * p**h * (1 - p) ** (
                    leng - h
                )
                out["binomial_terms"] += 1
        out["death_schedules"] += 1
        out["secret_samples"] += 4**k


def run():
    rng = Random(700613)
    out = Counter()
    deterministic(rng, out)
    sampled(out)
    for m, eps, rnd in product((1, 2, 5, 10), (Q(1, 5), Q(1, 100)), (True, False)):
        r, k, N = budget(m, eps, rnd)
        q = 2 * m - 1
        j = 2**q
        assert N == m * (1 + 2 * k * (1 + r * r))
        assert 9 * q * m <= eps * r
        if rnd:
            assert (3 * q * (m + 1) * m) ** 2 * j <= eps**2 * k
        else:
            assert 18 * q * (m + 1) * m * j * r * r <= eps * k
        out["budgets"] += 1
    assert out["orphan_events"] and out["removed_files"]
    return dict(out)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    expected = Path(__file__).with_suffix(".json")
    assert json.loads(expected.read_text(encoding="utf8")) == data
