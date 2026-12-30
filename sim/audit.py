"""Exact and optional independent cross-checks, with deterministic cases.

From MinSum-Lab: python -B -m sim.audit [--milp] [--output sim/logs/audit.json]
"""
from __future__ import annotations

import argparse
import itertools
import json
import platform
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

from . import (
    AdaptiveBinary, Binary, Decay, GreedyDual, KV, brute, cover_dp, frames,
    global_instance, interval_optimum, newest_optimum, opt_cost, optimum,
    run, score, verify_kv_reads,
)
from .exact import _all_states, _decode
from .model import unpack


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def naive_costs(xs):
    """Independent definition oracle for finite inputs (no Frame, no suffix fact)."""
    history, rows = [], []
    for t, raw in enumerate(xs, 1):
        history.extend(unpack(raw))
        row = []
        for mask in range(1 << len(history)):
            found = {}
            for i, x in enumerate(history):
                if mask >> i & 1:
                    if isinstance(x, KV):
                        found["key", x.key] = (x.tombstone if x.expires is not None
                                                and x.expires <= t else x.size)
                    elif isinstance(x, Decay):
                        found["row", i] = min([x.size] + [w for d, w in x.drops if d <= t])
                    else:
                        found["row", i] = x
            row.append(sum(found.values()))
        rows.append(row)
    return rows


def milp_reference(xs, k=None):
    """Optional numerical check, NOT an exact oracle. Independent state MILP."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_array

    charges = naive_costs(xs)
    columns, fees = {}, []
    for t, row in enumerate(charges):
        for s in range(1, len(row)):
            columns[t, s] = len(fees)
            fees.extend((0 if k else 1, row[s]))
    if not fees:
        return 0
    r, c, v, lo, hi = [], [], [], [], []
    def add(entries, a=-np.inf, b=np.inf):
        for col, val in entries:
            r.append(len(lo))
            c.append(col)
            v.append(val)
        lo.append(a)
        hi.append(b)
    for t, row in enumerate(charges):
        if k:
            add(((columns[t, s], 1) for s in range(1, len(row))), b=k)
        for i in range((len(row) - 1).bit_length()):
            add(((columns[t, s], 1) for s in range(1, len(row)) if s >> i & 1), a=1)
        for s in range(1, len(row)):
            j = columns[t, s]
            parts = [(j + 1, 1), (j, -1)]
            if (t - 1, s) in columns:
                parts.append((columns[t - 1, s], 1))
            add(parts, a=0)
    mat = coo_array((np.array(v, dtype=float),
                     (np.array(r, dtype=np.int32), np.array(c, dtype=np.int32))),
                    shape=(len(lo), len(fees))).tocsc()
    sol = milp(np.array(fees, dtype=float), integrality=np.ones(len(fees)),
               bounds=Bounds(0, 1), constraints=LinearConstraint(mat, lo, hi),
               options={"mip_rel_gap": 0.0, "time_limit": 30})
    require(sol.success and sol.mip_gap <= 1e-8, str(sol.message), xs)
    path = []
    for t, row in enumerate(charges):
        path.append(tuple(s for s in range(1, len(row)) if sol.x[columns[t, s]] > .5))
    trace = score(xs, path, k)
    require(abs(float(trace.cost) - sol.fun) <= 1e-6, "floating point MILP mismatch", xs, sol.fun, trace)
    return trace.cost


def check_base(counts):
    for n in range(7):
        for xs in itertools.product((None, 0, 1, 4), repeat=n):
            m = sum(x is not None for x in xs)
            exact, cubic = opt_cost(xs), opt_cost(xs, fast=False)
            require(exact == cubic == optimum(xs).cost, xs, exact, cubic)
            require(exact <= min(run(xs, G()).cost for G in (Binary, AdaptiveBinary)), xs)
            counts["base_inputs_knuth_cubic_witness"] += 1
            if n <= 5:
                ref = interval_optimum(xs).cost
                require(ref == exact, xs, ref, exact)
                counts["base_independent_interval"] += 1
            if m <= 3 and n <= 5:
                ref = cover_dp(xs).cost
                require(ref == exact, xs, ref, exact)
                counts["base_unrestricted_cover_dp"] += 1
            if n <= 3:
                require(brute(xs).cost == exact, xs)
                counts["base_all_paths"] += 1
            if n <= 4:
                for k in (1, 2, 3):
                    norm, gd = optimum(xs, k), run(xs, GreedyDual(k))
                    ref = interval_optimum(xs, k).cost
                    require(ref == norm.cost <= gd.cost <= k * ref, xs, k, norm, gd, ref)
                    counts["base_k_checks"] += 1


def check_dynamic(counts):
    alphabet = (None, KV("x", 10, 3), KV("x", 1), KV("y", 10),
                KV.delete("x", 2), KV("z", 0), KV("x", 8, 2, 1))
    for xs in itertools.product(alphabet, repeat=3):
        rows = naive_costs(xs)
        for f, row in zip(frames(xs), rows, strict=True):
            for s, z in enumerate(row):
                require(z == f.weight(s), xs, f, s, z)
                require(f.global_weight(s) == f.weight(f.project(s)) <= z, xs, f, s)
                counts["component_cost_and_projection"] += 1
        reduced = global_instance(xs)
        for k in (None, 1, 2):
            exact = brute(xs, k).cost
            direct = cover_dp(xs, k)
            dec = cover_dp(reduced, k)
            intervals = interval_optimum(xs, k)
            strict = newest_optimum(xs, k)
            require(exact == direct.cost == dec.cost == intervals.cost <= strict.cost,
                    xs, k, exact, direct, dec, intervals, strict)
            if exact < strict.cost:
                counts[f"strict_gap_k={k}"] += 1
            counts["LSM_brute_cover_global_interval"] += 1
            counts["KV_reads_checked"] += verify_kv_reads(xs, intervals.covers)
            if k:
                gd = run(xs, GreedyDual(k))
                require(exact <= gd.cost <= k * exact, xs, gd, direct)
                counts["LSM_greedy_dual"] += 1
    for xs in ([KV("x", 9), KV("x", 2), KV("x", 1)],
               [KV("x", 8, 3, 1), KV("y", 3), KV.delete("x", 1)],
               [(KV("x", 3), KV("x", 2)), None, KV("y", 1)]):
        reduced = global_instance(xs)
        choices = [tuple(_decode(s) for s in _all_states(f.universe)) for f in frames(xs)]
        for path in itertools.product(*choices):
            p, v = score(xs, path, lift=True), score(reduced, path)
            require(p.build <= v.build and p.read <= v.read and p.max_components <= v.max_components,
                    xs, path, p, v)
            counts["arbitrary_paths_lifted"] += 1
            counts["KV_reads_checked"] += verify_kv_reads(xs, p.covers)


def varied(seed=275032):
    rng = random.Random(seed)
    for i in range(96):
        n = rng.randrange(4, 8)
        xs = []
        for t in range(1, n + 1):
            w = rng.choice([0, 1, 3, 7, 13])
            d = rng.randrange(t + 1, n + 2)
            v = rng.randint(0, w)
            if i % 2:
                x = Decay(w, ((d, v), (d + 1, 0)))
            else:
                key = rng.randrange(3)
                x = KV(key, w, d, v) if rng.random() > .25 else KV.delete(key, w)
            if t > 1 and rng.random() < .20:
                xs.append(None)
            else:
                xs.append(x)
        if i % 6 == 0:
            xs[1:3] = [tuple(x for x in xs[1:3] if x is not None)]
        yield tuple(xs)


def check_varied(counts, use_milp):
    for i, xs in enumerate(varied()):
        n = sum(len(unpack(x)) for x in xs)
        for k in (None, 2):
            ref = interval_optimum(xs, k)
            if n <= 4:
                require(cover_dp(xs, k).cost == ref.cost, xs, ref)
                counts["larger_cover_dp"] += 1
            if use_milp:
                milp = milp_reference(xs, k)
                require(milp == ref.cost, xs, ref, milp)
                counts["numerical_milp_matches"] += 1
            require(newest_optimum(xs, k).cost >= ref.cost, xs, ref)
            counts["varied_inputs_times_objectives"] += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--milp", action="store_true", help="optional SciPy/HiGHS independent MILP check")
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    counts = Counter()
    check_base(counts)
    check_dynamic(counts)
    check_varied(counts, args.milp)
    result = {"status": "PROVED", "scope": "finite listed checks only",
              "python": platform.python_version(), "counts": dict(counts),
              "alphabet_base": [None, 0, 1, 4], "max_n_base": 6,
              "varied_seed": 275032, "MILP": "optional numerical cross-check only"}
    if args.milp:
        import scipy
        result["scipy"] = scipy.__version__
    text = json.dumps(result, ensure_ascii=False, indent=2)
    print(text)
    if args.output:
        args.output.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
