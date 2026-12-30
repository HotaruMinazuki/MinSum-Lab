"""Run from the MinSum-Lab root with python -B scheduling/check_pool.py."""
import argparse
import json
import random
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sim.exact import opt_cost, cover_dp
from sim.model import score
from pool_audit import simulate


def ordinary(v):
    if isinstance(v, (tuple, list)):
        return [ordinary(x) for x in v]
    return str(v) if isinstance(v, F) else v


def check(case, summary, *, compare=False, direct=False):
    try:
        a = simulate(case)
        y = a.certificate()
        optimal = opt_cost(case, fast=False)
        assert a.cost == score(case, a.frames).cost
        assert optimal <= a.cost <= 15 * optimal
        assert a.source + sum(bool(f) for f in a.frames) <= optimal
        assert y <= 2 * optimal - a.source
        if direct:
            assert cover_dp(case).cost == optimal
            summary["general_cover_dp"] += 1
        if compare:
            b = simulate(case, compress=False)
            assert (a.frames, a.cost, a.minted, y, a.read_meter, a.build_meter) == (
                b.frames, b.cost, b.minted, b.certificate(), b.read_meter, b.build_meter)
            summary["compressed_vs_explicit"] += 1
        if optimal and a.cost / optimal > F(summary["max_ratio"]):
            summary["max_ratio"] = str(a.cost / optimal)
            summary["case"] = ordinary(case)
            summary["alg"] = str(a.cost)
            summary["opt"] = str(optimal)
        summary["cases"] += 1
        summary["runs"] += len(a.runs)
        summary["absorbed_pools"] += a.absorbed
        summary["immediate_secondary"] += a.immediate
        summary["cuts"] += len(case) * (len(case) + 1) // 2
        summary["max_repeats"] = max(summary["max_repeats"],
                                     max((q.count for q in a.runs), default=0))
    except Exception:
        print("failed input", ordinary(case), flush=True)
        raise


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", type=int, default=5)
    parser.add_argument("--random", type=int, default=400)
    parser.add_argument("--seed", type=int, default=937)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("checks disabled by Python -O")
    summary = dict(cases=0, runs=0, general_cover_dp=0, compressed_vs_explicit=0,
                   max_ratio="0", cuts=0, max_repeats=0, absorbed_pools=0,
                   immediate_secondary=0, parameters=vars(args))
    example = [3, 13, None, None, 8] + [None] * 15
    bad = simulate(example, eager_equal=True)
    assert bad.invalid_pairs and not simulate(example).invalid_pairs
    old, fresh = bad.invalid_pairs[0]
    summary["failed_eager_equal"] = dict(
        weights=[3, 13, None, None, 8],
        witnesses=[(j.left, j.right) for j in (old, fresh)],
        service=[ordinary((j.until-j.scale, j.until)) for j in (old, fresh)])
    check(example, summary, compare=True, direct=True)
    alphabet = (None, 0, F(1, 3), 1, 2, 3)
    for n in range(args.depth + 1):
        for case in product(alphabet, repeat=n):
            direct = n <= 4 and sum(v is not None for v in case) <= 3
            check(case, summary, compare=n <= 4, direct=direct)
    special = [
        [15, 15] + [None] * 6 + [7, 7, None, 3, 3, F(3, 2), F(3, 2)] + [None] * 5,
        [(0, 1, 3), None, (0, 0), (F(1, 17), 0, 7), (4, 0)],
        [F(1, 2**128), None, 2, None, F(1, 3), 1],
        [2**100, F(1, 2**100), None, 2**100, 0, (0, 3), F(1, 2**100)],
        [F(1, 5**75), None] * 9,
        [F(1, 3), F(2, 3), F(4, 3), F(8, 3)] * 8,
        [1] * 42, [0] * 24, [None] * 37,
        [1, 3, 7, 15, 31] + [None] * 50,
        [15, 7, 3, 1] * 7 + [None] * 39,
        [1, 2, 4, 8, 16, 32] * 4 + [None] * 49,
    ]
    assert simulate(special[0]).immediate == 1
    for case in special:
        check(case, summary)
    r = random.Random(args.seed)
    sizes = (None, None, 0, F(1, 7), F(1, 2), 1, F(3, 2), F(15, 8), 2,
             F(9, 4), 3, 4, 5, 7, 8, 13, 15, 16, 17, 31, 32)
    for i in range(args.random):
        case = [r.choice(sizes) for _ in range(r.randint(2, 24))]
        if i % 4 == 0:
            case.extend([None] * r.randrange(1, 18))
        if i % 5 == 0:
            case[r.randrange(len(case))] = (0, F(3, 5), 4, 0)
        check(case, summary, compare=i % 8 == 0)
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
