"""Exact rational verification of the 1.249 oblivious-input lower bound."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial
from pathlib import Path
import json


C = Q(1249, 1000)


@lru_cache(None)
def exp_bounds(k):
    """Bounds on exp(-k/100). The special endpoint 101 means infinity."""
    if k == 101:
        return Q(0), Q(0)
    assert 0 <= k <= 100
    x = Q(k, 100)
    lower = sum((-x)**j / factorial(j) for j in range(12))
    return lower, lower + x**12 / factorial(12)


def probability_and_moment(i, j):
    lo, hi = exp_bounds(i)
    l2, h2 = exp_bounds(j)
    a = 1 + Q(i, 100)
    b = 1 + Q(j, 100)
    p = (lo - h2, hi - l2)
    m = (a*lo - b*h2, a*hi - b*l2)
    assert 0 <= p[0] <= p[1] <= 1 and 0 <= m[0] <= m[1] <= 1
    return p, m


def verify():
    rows = json.loads(Path(__file__).with_name("affine.json").read_text(encoding="ascii"))
    assert len(rows) == 11
    F = [[Q(n, 10**7) for n in line] for _, line, _ in rows]
    for a, b, d, e, f in F:
        assert C+b >= 0 and d >= 0 and e >= 0
        assert abs(a)+abs(b)+abs(d)+abs(e)+abs(f) < 1
    bounds, blocks = [], 0
    for k, (R, _, policy) in enumerate(rows):
        r = Q(R, 1000)
        assert 0 < r < 1
        # Coefficient order is 1, h, u, v, z, X, with X integrated over a block.
        candidates = [
            (0, 0, 0, 0, 0, 0), (r, -r, 0, 0, 0, -1),
            (r, -r, r, 0, 0, -2), (0, -r, r, 0, r, -1),
            (r, -r, 0, r, 0, -3),
        ]
        gap = [-x for x in F[k]]
        gap[0] += 1+(1-C)/r-C*r
        end = 0
        for length, j, s, L, t in policy:
            assert length > 0 and 0 <= j < len(F)
            assert 0 <= s <= 4 and 0 <= L <= 1 and 0 <= t <= 2
            blocks += 1
            p, m = probability_and_moment(end, end+length)
            end += length
            a, b, d, e, f = F[j]
            q = [(C+b)*H + d*U + e*V for H, U, V in
                 zip(candidates[s], candidates[L], candidates[t])]
            q[0] += a + r*f
            for l in range(5):
                gap[l] += q[l] * p[q[l] < 0]
            gap[0] += q[5] * m[q[5] < 0]
        assert end == 101
        bound = gap[0] + sum(min(x, 0) for x in gap[1:])
        assert bound > Q(1,100000)
        bounds.append(bound)
    return dict(states=len(F), transitions=blocks, minimum_slack=str(min(bounds)),
                decimal=float(min(bounds)), ratio=str(C))


def check_saving_recurrence():
    """Compare the compact recurrence with the block DP in small exact cases."""
    cases = 0
    for seq in product(((Q(1,2), Q(0)), (Q(73,125), Q(1,50)),
                        (Q(73,125), Q(1,4)), (Q(1,2), Q(5,2))), repeat=5):
        A = [Q(1)]
        K = [Q(0)]
        saving = {-1: Q(0), 0: Q(0)}
        h = u = v = z = Q(0)
        for i, (r, x) in enumerate(seq, 1):
            A.append(A[-1]/r)
            K.append(x*A[i])
            options = [saving[i-1]]
            for k in range(1, min(i, 3)+1):
                score = saving[i-k-1] + sum(A[j-1]-(j-i+k)*K[j]
                                           for j in range(i-k+1, i+1))
                if k == 2:
                    score += max(Q(0), K[i]-A[i-1]+A[i-2])
                options.append(score)
            saving[i] = max(options)
            a = r*(1-h)
            U = max(Q(0), a-x)
            V = max(U, a+r*u-2*x)
            H = max(V, a+r*u-r*(1-z)-x, a+r*v-3*x)
            assert H*A[i] == saving[i]-saving[i-1]
            assert 0 <= U <= V <= H <= r
            h, u, v, z = H, U, V, r
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(dict(certificate=verify(), block_checks=check_saving_recurrence()), indent=2))
