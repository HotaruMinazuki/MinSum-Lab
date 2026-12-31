"""Independent checks for binomial limits, zero runs and full-scan packing."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random

from .bounded_ratio import BoundedRatio, refined_layers
from .check_hard_random import exact_integrator
from .exact import cover_dp, opt_cost
from .hard_random import RandomK
from .model import Decay, KV, frames, run, score
from .pascal import Minimax, Pascal, Portfolio, RangePacking
from .pascal import layers, retain, unit_opt, volume


@lru_cache(None)
def tree_height(xs, k):
    """Minimize the maximum positive-row write count over possible last roots."""
    if not xs or not any(xs):
        return 0
    return min(max(tree_height(xs[:j], k)+int(any(xs[:j])),
                   xs[j], tree_height(xs[j+1:], k-1))
               for j in (range(len(xs)) if k > 1 else (len(xs)-1,)))


def check_minimax(xs, k, st):
    v = Minimax(k)
    cover = ()
    moves = Counter()
    for f in frames(xs):
        after = v.step(f.t, f.batch, cover, f.weight)
        for g in set(after)-set(cover):
            for i in range(len(f.sizes)):
                if g & (1 << i) and f.sizes[i]:
                    moves[i] += 1
        cover = after
        assert max(moves.values(), default=0) == v.phase == tree_height(xs[:f.t], k)
        st["minimax_prefixes"] += 1
    score(xs, run(xs, Minimax(k), k).covers, k)


def check_unit(st):
    for k in range(1, 9):
        for n in range(1, 61):
            xs = (1,)*n
            best = opt_cost(xs, k)
            assert best == unit_opt(k, n)
            r = layers(k, n)
            assert n*r <= 2*best
            assert best <= run(xs, Pascal(k), k).cost <= n*r
            assert retain(k, n) < k
            if n <= 3:
                assert cover_dp(xs, k).cost == best
            st["unit_dp"] += 1
        for r in range(1, 11):
            assert volume(k, r) == volume(k, r-1)+1+volume(k-1, r)
            assert volume(k, 2*r) >= 2*volume(k, r)
            assert layers(k, volume(k, r)) == r
            st["capacities"] += 1


def check_hybrid(st, rng):
    for k in range(3, 24):
        top = volume(k, k*k) << (k-1)
        assert layers(k, top) <= 4*k*k
        for r in range(1, 4*k*k+1):
            assert volume(k-1, 8*r) >= volume(k, r)
            st["boundary_tests"] += 1
    # Simulate both sides of a switch on short inputs by lowering only the
    # test threshold. No asymptotic claim is tested using these altered cutoffs.
    for k in range(1, 6):
        lv = refined_layers(k)
        integral = exact_integrator(lv, st)
        for _ in range(25):
            seq = tuple(rng.choice([0, 0, 1, 2, 4]) for _ in range(9))
            opt = opt_cost(seq, k)
            expectation = integral(seq, k)
            assert expectation <= lv[k].cost*(opt-sum(seq)) + k*sum(seq)
            seed = rng.randrange(10**8)
            leader, shadow = Random(seed), Random(seed)
            v = BoundedRatio(k, leader)
            if k > 2:
                assert v.limit == volume(k, k*k) << shadow.randrange(k)
                v.limit = 2
            u = RandomK(k, shadow, layers=lv)
            result = run(seq, v, k)
            original = run(seq, u, k)
            i = next((t for t in range(len(seq))
                      if k <= 2 or sum(x > 0 for x in seq[:t+1]) > v.limit), len(seq))
            assert result.covers[i:] == original.covers[i:]
            assert result.cost <= score(seq[:i], result.covers[:i], k).cost + original.cost
            st["switches"] += int(i < len(seq))
            st["shift_averages"] += 1

def check_packing(st, rng, digest):
    for d in range(1, 6):
        for xs in product((None, 0, 1, 3), repeat=4):
            m = sum(v is not None for v in xs)
            alg = run(xs, RangePacking(d))
            assert alg.max_components <= d
            assert alg.cost <= 5*layers(d, 2*m)*opt_cost(xs)
            p = Portfolio(d)
            h = run(xs, p, d)
            assert h.cost == p.build
            st["packing_fixed"] += 1
            st["portfolio_switches"] += p.switches
        for _ in range(18):
            xs = tuple(rng.choice((None, KV(0, 9, 2, 1), KV(1, 3), KV.delete(0),
                                   KV(2, 0), Decay(4, ((2, 0),)))) for _ in range(3))
            ref = RangePacking(d)
            r = run(xs, ref)
            m = sum(x is not None for x in xs)
            assert r.cost <= 5*layers(d, 2*m)*cover_dp(xs).cost
            assert r.max_components <= d
            st["packing_extended"] += 1
        for _ in range(10):
            xs = tuple(rng.choice((None, None, 0, 1, 2, 3, 11, 37, Q(2, 3))) for _ in range(45))
            p = Portfolio(d)
            hard = run(xs, p, d)
            ref = RangePacking(d)
            result = run(xs, ref)
            assert result.max_components <= d
            assert result.cost <= 5*layers(d, 2*ref.m)*opt_cost(xs)
            digest.update(f"{d},{hard.cost},{result.cost},{ref.build},{ref.virtual}\n".encode())
            st["portfolio_switches"] += p.switches
            st["packing_long"] += 1


def inspect():
    st = Counter()
    rng = Random(161337)
    digest = sha256()
    for k in range(1, 6):
        for xs in product((0, 1), repeat=8):
            check_minimax(xs, k, st)
    check_unit(st)
    check_hybrid(st, rng)
    check_packing(st, rng, digest)
    assert st["portfolio_switches"]
    return {"counts": dict(st), "digest": digest.hexdigest()}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).with_name("logs") / "pascal.json"
    result = inspect()
    if args.save:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(path.read_text("utf8"))
    print(result)


if __name__ == "__main__":
    main()
