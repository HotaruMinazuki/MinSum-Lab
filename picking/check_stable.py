"""Independent exhaustive check. Direct f,h,c transitions, all conflicts, all tie choices."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from random import Random

if not __debug__:
    raise RuntimeError("enable assertions")
rng = Random(19847)
dcheck = rcheck = 0


def test(n, C, f, h, c, depth, israndom=False):
    global dcheck, rcheck
    a = [u + v for u, v in zip(f, h)]
    b = [u - v for u, v in zip(c, h)]
    I = range(n)
    zero = frozenset()

    def R(w):
        if any(b[i] == 0 for i in w):
            return Q(1)
        t = [Q(a[i], b[i]) for i in w]
        m = max(t)
        return min((len(w) + sum(t)) / (1 + sum(t)), 1 + 1 / m if m else Q(len(w)))

    rho = max([R(w) for w in C] + [Q(1)])

    @cache
    def edges(S):
        return [w for w in C if w <= S]

    @cache
    def opts(S):
        if not edges(S):
            return {(S, 0)}
        return {(T, c[i] + v) for i in S for T, v in opts(S - {i})}

    @cache
    def online(S, z):
        if not edges(S):
            return {(S, z, 0)}
        out = set()
        for w in edges(S):
            Z = list(z)
            cand = [i for i in w if not b[i]]
            if not cand:
                m = max(Q(a[i], b[i]) for i in w)
                if m and R(w) == 1 + 1 / m:
                    cand = [i for i in w if Q(a[i], b[i]) == m]
                else:
                    e = min(b[i] - z[i] for i in w)
                    for i in w:
                        Z[i] += e
                    cand = [i for i in w if Z[i] == b[i]]
            for i in cand:
                Y = Z[:]
                Y[i] = 0
                out.update((U, g, c[i] + v) for U, g, v in online(S - {i}, tuple(Y)))
        return out

    if israndom:
        assert len(set(b)) == 1
        H = sum(Q(1, j) for j in range(1, n + 1))
        T = Q(sum(a), b[0])
        r = H * (1 + T) / (1 + H * T)
        lam = [(r - 1) * Q(a[i], b[i]) for i in I]

    def visit(path, D, A, P, U, exp, miss):
        global dcheck, rcheck
        if len(path) == depth:
            return
        for i in I:
            E = {}
            B = {}
            trace = path + (i,)
            for S, v in D.items():
                for W, ev in opts(S | {i}):
                    cost = v + f[i] + (h[i] if i in S else 0) + ev
                    E[W] = min(E.get(W, cost), cost)
            opt = min(x + sum(c[j] for j in S) for S, x in E.items())
            for (S, z), v in A.items():
                zz = list(z)
                zz[i] = 0
                for W, u, ev in online(S | {i}, tuple(zz)):
                    cost = v + f[i] + (h[i] if i in S else 0) + ev
                    B[W, u] = max(B.get((W, u), cost), cost)
                    assert cost + sum(c[j] for j in W) <= rho * opt
                    dcheck += 1
            M = U
            PP = {}
            ex = exp
            ms = miss
            if israndom:
                if len(set(path)) < n:
                    ms += int(i not in path)
                else:
                    ms += int(U == {i})
                assert opt == sum(a[j] for j in trace) + ms * b[0]
                if i in U:
                    M = U - {i} or frozenset(I)
                for S, p in P.items():
                    ex += p * (f[i] + (h[i] if i in S else 0))
                    V = S | {i}
                    if len(V) < n:
                        PP[V] = PP.get(V, 0) + p
                        continue
                    if len(set(path)) < n:
                        F = [x + (1 - sum(lam)) / n for x in lam]
                    elif i in U:
                        keep = lam[i] / (lam[i] + (1 - sum(lam)) / len(U))
                        F = [
                            (keep if j == i else 0) + ((1 - keep) / len(M) if j in M else 0)
                            for j in I
                        ]
                    else:
                        F = [int(j == i) for j in I]
                    for j, y in enumerate(F):
                        if y:
                            ex += p * y * c[j]
                            PP[V - {j}] = PP.get(V - {j}, 0) + p * y
                assert sum(PP.values()) == 1
                assert ex + sum(p * sum(c[j] for j in S) for S, p in PP.items()) <= r * opt
                rcheck += 1
            visit(trace, E, B, PP, M, ex, ms)

    visit((), {zero: 0}, {(zero, (0,) * n): 0}, {zero: Q(1)}, frozenset(I), 0, 0)


n = 4
subs = [frozenset(i for i in range(n) if 2**i & bits) for bits in range(1, 2**n)]
families = 0
for size in range(7):
    for C in combinations(subs, size):
        if any(x < y or y < x for x, y in combinations(C, 2)):
            continue
        families += 1
        for _ in range(3):
            f, h, b = [[rng.randrange(4) for j in range(n)] for _ in range(3)]
            test(n, C, f, h, [x + y for x, y in zip(h, b)], 5)
assert (dcheck, families) == (910062, 167)
print("det", dcheck, families, flush=True)
for n in range(2, 6):
    for _ in range(4):
        f, h = [[rng.randrange(4) for j in range(n)] for _ in range(2)]
        test(
            n,
            [frozenset(range(n))],
            f,
            h,
            [4 + x for x in h],
            {2: 11, 3: 8, 4: 6, 5: 6}[n],
            True,
        )
assert (rcheck, dcheck) == (155696, 1161942)
print("rand", rcheck, "det incl uniform", dcheck)
