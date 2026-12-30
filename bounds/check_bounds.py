"""Reproduce exact combinatorial checks in this directory. No third-party modules."""
from __future__ import annotations

from itertools import product
import json
from math import comb
from random import Random

from schedules import (bits, check_kraft, convert, deterministic_bound,
                       deterministic_reads, incidence_certificate, laminar_ends,
                       OnlineShift, phase_depth, run_schedule, shifted_width,
                       union, validate, weighted_cost)


def all_covers(u: int):
    masks = [i for i in range(1,u+1) if i & u == i]
    for k in range(1 << len(masks)):
        cover = frozenset(mask for j,mask in enumerate(masks) if k >> j & 1)
        if union(cover) == u:
            yield cover


def small_histories():
    cover_table = {u: list(all_covers(u)) for u in [0, 1, 3, 7]}
    n = 0
    # Each 3-item arrival partition, with zero or one extra empty batch.
    for base in [[1,2,4],[3,4],[1,6],[7]]:
        for batches in [base] + [base[:i]+[0]+base[i:] for i in range(len(base)+1)]:
            u, lists = 0, []
            for b in batches:
                u |= b
                lists.append(cover_table[u])
            for path in product(*lists):
                history = list(path)
                out = convert(batches, history)
                incidence_certificate(history, out.history)
                check_kraft(batches, history)
                n += 1
    return {"cover_counts": {k:len(v) for k,v in cover_table.items()}, "paths": n}


def arbitrary_large(seed=20261230, repeats=700):
    rng = Random(seed)
    longest = 0
    for _ in range(repeats):
        u = 0
        previous = frozenset()
        batches, source = [], []
        for _ in range(rng.randint(1, 64)):
            k = rng.choice([0,0,0,0,1,1,2,3])
            x = ((1 << k)-1) << u.bit_count()
            batches.append(x)
            u |= x
            keep = {s for s in sorted(previous) if rng.randrange(5) < 3}
            missing = u & ~union(keep)
            for _ in range(rng.randrange(4)):
                y = rng.getrandbits(u.bit_length()) & u
                if y:
                    keep.add(y)
                    missing &= ~y
            if missing:
                keep.add(missing)
            previous = frozenset(keep)
            source.append(previous)
        out = convert(batches, source)
        incidence_certificate(source, out.history)
        check_kraft(batches, source)
        longest = max(longest, u.bit_count())
        # Random LSM costs with varying item sizes, overwrites and expiration.
        data = [(rng.randrange(9),rng.randrange(100),rng.randrange(80)) for _ in bits(u)]
        def cost(t, s):
            newest = {}
            for b in bits(s):
                key, price, expires = data[b.bit_length()-1]
                newest[key] = price if t < expires else min(1, price)
            return sum(newest.values())
        b1,r1 = weighted_cost(source, cost)
        b2,r2 = weighted_cost(out.history, cost)
        assert r2 <= r1 and b2 <= 2*b1
    return {"seed": seed, "paths": repeats, "max_items": longest}


def all_ends(max_m=9):
    count = 0
    for m in range(1,max_m+1):
        for e in product(*(range(i,m) for i in range(m))):
            f = laminar_ends(list(e))
            for i in range(m):
                assert i <= f[i] <= e[i]
                assert max(f[i:f[i]+1]) == f[i]
                if e[i] < m-1:
                    assert f[f[i]+1] >= e[i]+1
            count += 1
    return {"max_epochs": max_m, "end_vectors": count}


def schedules(max_power=10):
    m = 1 << (max_power+6)
    reads, writes = run_schedule(m)
    assert max(writes) <= deterministic_bound(m)
    for i, r in enumerate(reads, 1):
        assert r == deterministic_reads(i) and r <= deterministic_bound(i)
    rows = []
    for h in range(max_power+1):
        n = 1 << h
        sr = [0]*n
        sw = [0]*n
        for shift in range(n):
            rr,ww = run_schedule(n,shift)
            for i in range(n):
                sr[i] += rr[i]
                sw[i] += ww[i]
        assert 2*max(sr) <= (h+2)*n
        assert 2*max(sw) <= (h+3)*n
        rows.append({"m":n,"max_mean_reads":max(sr)/n,
                     "max_mean_writes":max(sw)/n,
                     "deterministic_bound":deterministic_bound(n)})
    for h in range(1025):
        assert comb(2*phase_depth(h), phase_depth(h)) >= 1<<h
    for seed in range(50):
        driver = OnlineShift(seed)
        widths = [driver.append() for _ in range(1024)]
        assert widths == [shifted_width(t, driver.shift) for t in range(1, 1025)]
    return {"det_m": m, "max_det_reads": max(reads), "max_det_builds":max(writes),
            "shift_horizons": rows, "tested_capacity_through_h": 1024}


def exact_aba():
    batches = [1,2,4]
    def decreasing(t, s):
        return (3 if s&1 and t < 2 else 0) + (3 if s&2 else 0) + int(bool(s&4))
    def lsm(t, s):
        return (1 if s&4 else 3 if s&1 else 0) + (3 if s&2 else 0)
    paths = [list(p) for p in product(all_covers(1),all_covers(3),all_covers(7))]
    strict = []
    def add(stack, t, history):
        if t == 3:
            strict.append(history)
            return
        for i in range(len(stack)+1):
            st = stack[:i]+[union(stack[i:]) | (1<<t)]
            add(st, t+1, history+[frozenset(st)])
    add([], 0, [])
    out = {}
    for cost in [decreasing, lsm]:
        for kind, family in [("general", paths),("strict", strict)]:
            for p in family:
                validate(batches,p)
            pair = (min(sum(weighted_cost(p,cost)) for p in family),
                    min(weighted_cost(p,cost)[0] for p in family if max(map(len,p)) <= 2))
            assert pair == ((12,7) if kind=="general" else (13,10))
            out[f"{cost.__name__}_{kind}"] = {"sum":pair[0], "k2_build":pair[1]}
    return {"all_histories":len(paths), "all_strict":len(strict), "opt":out}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    print(json.dumps({"ABA":exact_aba(), "small_histories":small_histories(),
                      "arbitrary":arbitrary_large(), "ends":all_ends(),
                      "schedules":schedules()}, indent=2))
