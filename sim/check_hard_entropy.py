"""Exact finite audit of research/HARD_ENTROPY.md. Run with Python -B -m."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import ceil, floor
from random import Random

from . import compact_cost, cover_dp, opt_cost, run
from .hard_entropy import (coefficient_upper, competitive_bound, log_interval,
                           parameters, policy)
from .hard_random import Progress


def audit_integrator(layers, counts):
    """Integrate actual costs, all growth charges, and child mass per step."""
    @lru_cache(None)
    def integrate(ws, j):
        if not ws:
            return F(0), ()
        if not ws[0]:
            total, tail = integrate(ws[1:], j)
            return total, (F(0), *tail)
        n = len(ws)
        opt = F(compact_cost(ws, [1]*n, j))
        if j == 1:
            return opt, (F(0),)*n
        data = Progress(j, layers)
        c, beta, q = data.c, data.beta, data.q
        lam = coefficient_upper(q)
        dual = [F(0)]*n
        points = [F(0)]*n
        alphas = []
        def record(a, t, g, y, d, K):
            alpha = K*d/(c*(beta+y+d))
            assert 0 <= alpha <= g
            assert K*d+c*g*max(0, 1-y-d) == layers[j].cost*alpha
            alphas.append(alpha)
            points[t] += d
            for s in range(a, t+1):
                dual[s] += alpha
            counts["pairs"] += 1
            counts["positive_duals"] += int(alpha > 0)

        z = [data.feed(w, record) for w in ws]
        mass, T = data.table.mass, data.total
        W = mass[-1]
        assert sum(alphas) <= opt-W
        assert all(dual[i] <= mass[i] for i in range(n))
        charges = [mass[i]*(z[i]-points[i]) for i in range(n)]
        for i in range(1, n):
            assert charges[i] == min(mass[i]*(1-points[i]), q*ws[i])
        cuts = sorted({F(0), F(1)} | {(-s) % 1 for s in T})
        seen = [Counter() for _ in ws]
        expected = F(0)
        hit = [F(0)]*n
        for l, r in zip(cuts, cuts[1:]):
            theta, p = (l+r)/2, r-l
            start, total = 1, ws[0]
            for i in range(1, n+1):
                if i == n or floor(T[i+1]+theta) > floor(T[i]+theta):
                    if i < n:
                        total += mass[i+1]
                        hit[i] += p
                        seen[i][F(0)] += p
                    if start < i:
                        cost, child = integrate(ws[start:i], j-1)
                        total += cost
                        for t in range(start, i):
                            charges[t] += p*child[t-start]
                    start = i+1
                else:
                    seen[i][mass[i]-mass[start]] += p
            expected += p*total
            counts["shift_cells"] += 1
        assert z == hit
        assert opt <= expected <= W+layers[j].cost*sum(alphas)+sum(charges)
        assert expected <= competitive_bound(layers[:j+1])*opt
        entropy_lo = entropy_hi = F(0)
        for i, w in enumerate(ws):
            if w == 0:
                assert charges[i] == 0
                continue
            lo, hi = log_interval(W/w)
            entropy_lo += w*lo
            entropy_hi += w*hi
            if not i:
                assert charges[i] == 0
                continue
            K, dist = mass[i], seen[i]
            assert sum(dist.values()) == 1
            assert dist[0] >= min(1, q*w/K)
            # For every possible suffix, check the stronger discrete bound
            # before taking logs in (4), even when some interior weights vanish.
            progress = q*w/K
            for h in range(i-1, -1, -1):
                progress = F(1) if h == 0 else progress+q*ws[h]/mass[h]
                assert sum(p for m, p in dist.items() if m <= K-mass[h+1]) >= min(1, progress)
                counts["suffix_checks"] += 1
            # Direct lower bound on the expected potential drop, rounded inward.
            drop = dist[0]+sum(p*log_interval((K+w)/(m+w))[0] for m, p in dist.items())
            assert lam*w*drop >= K*(z[i]-points[i])
            assert charges[i] <= lam*w*(1+log_interval(1+K/w)[1])
            counts["positive_steps"] += 1
        assert sum(charges) <= lam*(W+entropy_hi)
        assert entropy_lo <= opt*log_interval(2*j)[1]
        counts["calls"] += 1
        return expected, tuple(charges)
    return integrate


def audit(seed=481953):
    rng = Random(seed)
    out = {"seed": seed}
    for finite in (False, True):
        counts = Counter()
        bounds = {}
        peak = F(0)
        for k in range(1, 10):
            layers = parameters(k, finite=finite)
            ratio_bound = competitive_bound(layers)
            bounds[k] = ceil(ratio_bound*10**6)
            integrate = audit_integrator(layers, counts)
            def trial(xs, cross=False):
                nonlocal peak
                opt = opt_cost(xs, k)
                if cross:
                    assert opt == cover_dp(xs, k).cost
                    counts["arbitrary_cover_cross_checks"] += 1
                cost, _ = integrate(tuple(F(x) for x in xs if x is not None), k)
                assert opt <= cost <= ratio_bound*opt
                if opt:
                    peak = max(peak, cost/opt)
                path = run(xs, policy(k, rng, finite=finite))
                assert path.max_components <= k and path.cost >= opt
                counts["inputs"] += 1
            if 2 <= k <= 4:
                for n in range(1, 6):
                    for xs in product((0, 1, 5), repeat=n):
                        trial(xs, n <= 3)
            for xs in ((), (None, None), (0, 0, 0), (0, None, 0, 7, 1, 0),
                       (10**70, 0, 1, 0, 0, 10**90, 1),
                       (F(1, 10**80), 1, F(1, 10**40), 0, 0, 0),
                       (10**8, 13, 3, 1, 0, 0, 0, 0, 0, 0),
                       (1,)*12, (128, 64, 32, 16, 8, 4, 2, 1, 0, 0)):
                trial(xs)
            for _ in range(25):
                trial(tuple(rng.choice((None, 0, 1, 2, 9, 17, 127)) for _ in range(rng.randint(5, 11))))
            split = [(2, 0), None, (1, 2, 3), (0, 0), 1, None, (0, 9)]
            single = [sum(x) if isinstance(x, tuple) else x for x in split]
            a = run(split, policy(k, Random(7), finite=finite))
            b = run(single, policy(k, Random(7), finite=finite))
            assert a.cost == b.cost and a.max_components == b.max_components <= k
            counts["split_batch_checks"] += 1
        out["finite" if finite else "asymptotic"] = {
            "counts": dict(counts), "bound_ceiling_millionths": bounds,
            "largest_observed_expectation_ratio_ceiling_millionths": ceil(peak*10**6)}
    return out


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
