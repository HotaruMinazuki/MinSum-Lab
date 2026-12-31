"""Exact shift-cell integration and worst-path growth audit for HARD_BUDGET."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from math import ceil, floor
from random import Random

from . import compact_cost, cover_dp, opt_cost, run
from .hard_budget import BudgetK, BudgetProgress, competitive_bound, next_threshold, parameters
from .hard_entropy import log_interval


def grid(K, T, F):
    """Independent linear scan of the geometric grid, for the audit only."""
    u = Q(1) if T is None else T
    base = 2 if T is None else F
    while u <= K:
        u *= base
    while u/base > K:
        u /= base
    assert K < u <= K*base
    return u


def integrator(levels, counts):
    F = levels[-1].factor
    @lru_cache(None)
    def visit(ws, j, T):
        if not ws:
            return Q(0), Q(0), Q(0)
        if ws[0] == 0:
            return visit(ws[1:], j, T)
        W = sum(ws)
        assert T is None or W < T
        n = len(ws)
        opt = Q(compact_cost(ws, [1]*n, j))
        if j == 1:
            return opt, Q(0), Q(0)
        counts["calls"] += 1
        data = BudgetProgress(j, levels, T)
        c, beta, q = data.c, data.beta, data.q
        dual = [Q(0)]*n
        paid = [Q(0)]*n
        alphas = []
        def record(a, i, g, y, d, K):
            alpha = K*d/(c*(beta+y+d))
            assert 0 <= alpha <= g
            assert K*d+c*g*max(0, 1-y-d) == levels[j].cost*alpha
            alphas.append(alpha)
            paid[i] += d
            for s in range(a, i+1):
                dual[s] += alpha
                if alpha:
                    assert K < grid(data.table.mass[s], T, F)
            counts["positive_duals"] += int(alpha > 0)

        z = [data.feed(w, record) for w in ws]
        M, B = data.table.mass, data.total
        assert sum(alphas) <= opt-W
        assert all(dual[i] <= M[i] for i in range(n))
        crossed = [False]*n
        fee, forced = Q(0), Q(0)
        for i in range(1, n):
            u = grid(M[i], T, F)
            assert u == next_threshold(M[i], T, F)
            crossed[i] = M[i+1] >= u
            if crossed[i]:
                counts["root_crossings" if T is None else "child_crossings"] += 1
                counts["exact_hits"] += int(M[i+1] == u)
                counts["multi_hits"] += int(M[i+1] >= u*(2 if T is None else F))
                assert z[i] == 1
                forced += M[i]
            else:
                assert z[i] == min(1, paid[i]+q*ws[i]/M[i])
            fee += M[i]*(z[i]-paid[i])
        if T is None:
            assert forced <= 2*W
        assert sum(ws[i]*sum(crossed[i+1:]) for i in range(n)) == forced
        cuts = sorted({Q(0), Q(1)} | {(-s) % 1 for s in B})
        expected, mean_growth, worst_growth = Q(0), Q(0), Q(0)
        hit = [Q(0)]*n
        for lo, hi in zip(cuts, cuts[1:]):
            theta, p = (lo+hi)/2, hi-lo
            total, growth, maximum = ws[0], fee, fee
            start = 1
            child_cap = list(ws)
            for i in range(1, n+1):
                if i < n and floor(B[i+1]+theta) == floor(B[i]+theta):
                    assert not crossed[i]
                    continue
                if i < n:
                    hit[i] += p
                    total += M[i+1]
                if i > start:
                    V = M[start]
                    U = grid(V, T, F)
                    cap = U-V
                    assert M[i]-V < cap
                    if T is None:
                        assert cap <= V
                    else:
                        assert F*cap <= (F-1)*T
                    for h in range(start, i):
                        child_cap[h] = cap
                    child_cost, child_mean, child_max = visit(ws[start:i], j-1, cap)
                    total += child_cost
                    growth += child_mean
                    maximum += child_max
                    counts["strict_caps"] += 1
                start = i+1
            if T is not None:
                for i, w in enumerate(ws):
                    if w:
                        h = sum(crossed[i+1:])
                        assert child_cap[i]*F**h <= T
                        counts["per_batch_grid_bounds"] += 1
            expected += p*total
            mean_growth += p*growth
            worst_growth = max(worst_growth, maximum)
            counts["shift_cells"] += 1
        assert hit == z
        assert opt <= expected <= W+levels[j].cost*sum(alphas)+mean_growth
        if T is None:
            entropy_hi = sum(w*log_interval(W/w)[1] for w in ws if w)
            rho = 1/log_interval(F)[0]+q*F
            assert mean_growth <= worst_growth <= (2+2*q)*W+rho*entropy_hi
            assert expected <= competitive_bound(levels)*opt
        return expected, mean_growth, worst_growth
    return visit


def audit(seed=108845):
    rng = Random(seed)
    counts = Counter()
    maxima = {}
    for F in (2, 3, 7):
        for val in (Q(1, 10**70), Q(1), Q(10**72), Q(1, 3)):
            for t in (None, F*val, F**21*val, val+Q(1, 10**83)):
                assert grid(val, t, F) == next_threshold(val, t, F)
                counts["grid_checks"] += 1
        peak = Q(0)
        for k in range(1, 9):
            levels = parameters(k, F)
            exact = integrator(levels, counts)
            def trial(xs, cross=False):
                nonlocal peak
                opt = opt_cost(xs, k)
                if cross:
                    assert opt == cover_dp(xs, k).cost
                    counts["cover_cross_checks"] += 1
                cost, mean, maximum = exact(tuple(Q(x) for x in xs if x is not None), k, None)
                assert opt <= cost <= competitive_bound(levels)*opt
                assert 0 <= mean <= maximum
                if opt:
                    peak = max(peak, cost/opt)
                path = run(xs, BudgetK(k, rng, factor=F))
                assert path.max_components <= k and path.cost >= opt
                counts["inputs"] += 1
            if k in (2, 3, 4):
                for n in range(1, 6):
                    for xs in product((0, 1, 3), repeat=n):
                        trial(xs, n <= 3)
            for xs in ((), (None, None), (0, 0, 0), (0, None, 0, 1, 0, 1, 1, 0),
                       (Q(1, 10**70), 0, 1, 0, 0, 10**100, 1),
                       (10**60, 1, 0, 10**40, 0, 1, 0, 0, 0),
                       (2**18, 1, 2, 4, 8, 16, 32, 64, 128, 256),
                       (2**16, 2**9, 2**3, 1, 1, 2, 4, 8, 16),
                       (1024, 1, 0, 2, 7, 13, 202, 0, 0, 0, 0),
                       (1,)*12, (1, 1, 2, 4, 8, 16, 32)):
                trial(xs)
            for _ in range(16):
                trial(tuple(rng.choice((None, 0, 1, 2, 7, 19, 129)) for _ in range(rng.randint(5, 11))))
            split = [(0, 0), (1, 7), None, (0, 1), (0, 0), (1, 3), 0, 3]
            xs = [sum(v) if isinstance(v, tuple) else v for v in split]
            a = run(split, BudgetK(k, Random(7), factor=F))
            b = run(xs, BudgetK(k, Random(7), factor=F))
            assert a.cost == b.cost and a.max_components == b.max_components <= k
            counts["split_batch_checks"] += 1
        maxima[F] = ceil(peak*10**6)
    return {"seed": seed, "counts": dict(counts),
            "largest_observed_expectation_ratio_ceiling_millionths_by_factor": maxima}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
