"""Exact small audits for NORMAL_FORMS.md and SPREAD.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, prod
from pathlib import Path
from random import Random
import argparse
import json

from .model import KV, frames, members, union


def subadditive(vals, ctr):
    assert vals[0] == 0
    for s, a in enumerate(vals):
        for t, b in enumerate(vals):
            assert max(a, b) <= vals[s | t] <= a+b
            ctr["union_pairs"] += 1


def copies(ctr):
    for sizes in product((1, 2, 3), repeat=3):
        if sum(sizes) > 7:
            continue
        groups = [((1 << n)-1) << sum(sizes[:i]) for i, n in enumerate(sizes)]
        lifts = [union(groups[i] for i in range(3) if b >> i & 1) for b in range(8)]
        reps = list(product(*(members(g) for g in groups)))
        assert len(reps) == prod(sizes)
        prev = None
        for drop in range(3):
            # Nonmonotone cost at the full set. Its minimum-superset
            # envelope is monotone, and can fall at every nonempty set.
            raw = [sum(max(1, n-drop) for i, n in enumerate(sizes) if s >> i & 1)
                   for s in range(8)]
            raw[-1] = max(1, max(sizes)-drop)
            c = [min(v for t, v in enumerate(raw) if t & s == s) for s in range(8)]
            subadditive(c, ctr)
            f = [min(c[b]+(t & ~g).bit_count() for b, g in enumerate(lifts))
                 for t in range(1 << sum(sizes))]
            assert [f[g] for g in lifts] == c
            subadditive(f, ctr)
            assert all(f[1 << i] == 1 for i in range(sum(sizes)))
            if prev:
                assert all(x <= y for x, y in zip(f, prev))
            prev = f
            for t, w in enumerate(f):
                projected = [sum(1 << i for i, r in enumerate(rs) if r & t)
                             for rs in reps]
                assert sum(c[x] for x in projected) <= w*len(reps)
                ctr["representatives"] += len(reps)
                ctr["virtual_sets"] += 1


def rand_cover(rng, universe, old):
    keep = {s for s in sorted(old) if rng.randrange(2)}
    for _ in range(rng.randrange(3)):
        keep.add(rng.randrange(universe+1))
    keep.add((universe ^ union(keep)) | rng.randrange(universe+1))
    keep.discard(0)
    assert union(keep) == universe
    return frozenset(keep)


def expand_time(rng, ctr):
    for M in (1, 2, 5, 9):
        for _ in range(35):
            old = sample = frozenset()
            fine = coarse = 0
            c = [0]
            for t in range(1, 9):
                c = [max(F(0), w-F(rng.randrange(4), 7)) for w in c]
                c.append(F(rng.randrange(13), rng.randrange(1, 9)))
                n = (1 << len(c))-1
                def price(s):
                    return sum(c[b.bit_length()-1] for b in members(s))
                actual = []
                for _ in range(M):
                    new = rand_cover(rng, n, old)
                    fine += len(new)+sum(max(1, ceil(M*price(g))) for g in new-old)
                    actual.append(new)
                    old = new
                    ctr["microframes"] += 1
                best = min(actual, key=len)
                coarse += M*(len(best)+sum(price(g) for g in best-sample))
                assert coarse <= fine
                sample = best
                ctr["sampled_frames"] += 1


def lift_keys(xs):
    widths, all_rows, choices = {}, [], []
    j = 0
    for row in xs:
        out = []
        for x in row:
            a, m, b = x.key, x.size, x.tombstone
            q = widths[a] = max(1, widths.get(a, 0), m)
            choices.append([1 << (j+i) for i in range(max(m, 1))])
            for i in range(q):
                out.append(KV(f"{a}/{i}", int(i < m), x.expires,
                              F(b, m) if i < m else 0))
            j += q
        all_rows.append(out)
    return list(frames(all_rows)), choices


def transfer(path, src, dst, to_units, choices, ctr):
    live = {}
    old = frozenset()
    bill = 0
    for step, a, b in zip(path, src, dst, strict=True):
        live = {k: v for k, v in live.items() if k in step}
        for g in step:
            if g in live:
                ctr["frozen"] += 1
                continue
            if to_units:
                # All current clone heads of each original key in g.
                image = union(q for i, q in enumerate(choices)
                              if a.latest & g & (1 << i))
            else:
                image = sum(1 << i for i, rep in enumerate(choices)
                            if rep & g and b.latest & (1 << i))
            live[g] = b.project(image)
        out = frozenset(live.values()) - {0}
        assert len(out) <= len(step) and union(out) == b.universe
        bill += len(out)+sum(b.weight(g) for g in out-old)
        old = out
        ctr["frozen_frames"] += 1
    return bill


def lsm(rng, ctr):
    cases = [
        [(KV("a", 3, 3, 1), KV("b", 1)), (), (), (KV("a", 1),),
         (KV("b", 0),), (KV("a", 2, 7, 0),), ()],
        [(KV("a", 2, 2, 1),), (), (KV("a", 0), KV("b", 2, 5, 1)),
         (KV("a", 3, 6, 2),), (), ()],
    ]
    for xs in cases:
        base = list(frames(xs))
        units, choices = lift_keys(xs)
        full = []
        j = 0
        widths = {}
        for row in xs:
            for x in row:
                q = widths[x.key] = max(widths.get(x.key, 0), x.size, 1)
                full.append(((1 << q)-1) << j)
                j += q
        def random_path(fs):
            result, bill, old = [], 0, frozenset()
            for frame in fs:
                new = rand_cover(rng, frame.universe, old)
                result.append(new)
                bill += len(new)+sum(frame.weight(g) for g in new-old)
                old = new
            return result, bill
        for _ in range(60):
            p, b = random_path(base)
            assert transfer(p, base, units, True, full, ctr) <= b
            p, b = random_path(units)
            bills = [transfer(p, units, base, False, reps, ctr)
                     for reps in product(*choices)]
            assert sum(bills) <= b*len(bills)
            ctr["lsm_path_pairs"] += 1
    # Invalid shortcut: the second copy drops to zero, its chance of
    # representing a head still costing one is one half.
    bad = list(frames([(KV("a", 1), KV("b", 1, 2, 0)), ()]))[-1]
    original = list(frames([KV("a", 2, 2, 1), None]))[-1]
    assert original.weight(1)/F(2) == F(1, 2) > bad.weight(2) == 0
    ctr["invalid_binary_drop"] += 1
    for m in range(1, 13):
        for p in range(m+1):
            for j in range(m+1):
                assert F(j, m)*p == j*F(p, m)
                ctr["proportional_decay"] += 1


def spread(ctr):
    out = []
    for x in map(F, ("0.52", "0.55", "0.60", "0.65", "0.69", "0.70",
                     "0.705", "0.707", "0.7071", "0.707106")):
        a, s, delta = 2*x/(1+x), 2*x-1, 1-2*x*x
        b = s/a
        ds = [F(0)]
        while ds[-1] <= b:
            d = ds[-1]
            ds.append((delta+2*x*d)/(1+a*d))
            assert ds[-1] > d
        amount = F(3)
        for d, nxt in reversed(list(zip(ds[:-1], ds[1:]))):
            v = amount*(2*x-a*d)/(1+a*d)
            assert v >= 1
            assert amount-x*v == amount*nxt
            assert (1-2*x)*amount+(1-x)*v+a*d*(amount+v) == amount*nxt
            amount += v
            ctr["growth_steps"] += 1
        assert amount == 3*prod((1+2*x)/(1+a*d) for d in ds[:-1])
        out.append({"ratio": str(1+x), "rounds":len(ds)-1, "spread":ceil(amount)})
    # W=U^2, use perfect squares for an exact square-root map.
    for q in product(range(1, 6), repeat=4):
        u = F(max(q), min(q))
        original = [z*z for z in q]
        virtual = [z*q[0] for z in q]
        factors = [F(p, v) for p, v in zip(original, virtual)] + [F(1)]
        assert F(max(virtual), min(virtual)) == u
        assert max(factors)/min(factors) == u
        ctr["compression_cases"] += 1
    return out


def check():
    ctr = Counter()
    rng = Random(219451)
    copies(ctr)
    expand_time(rng, ctr)
    lsm(rng, ctr)
    return {"growth": spread(ctr), "counts": dict(ctr)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    save = parser.parse_args().save
    data = check()
    path = Path(__file__).with_name("logs")/"reductions.json"
    if save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
