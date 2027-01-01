"""Small exact LP, arbitrary hereditary families and prefix audits for GUARD.md."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from .guard import Guarded, Priority, Reserve, joint, single
from .stable import optimum


def lp(t, g):
    # Maximize z. Revenues T+y_i must cover z and each inverse guard.
    d = len(t)
    eq = [1 + x for x in t] + [0, 1]
    constraints = []
    for j in range(d):
        e = [int(i == j) for i in range(d)]
        row = [t[i] + e[i] for i in range(d)]
        constraints.append(e + [0, 0])
        constraints.append(row + [-1, 0])
        if g[j]:
            constraints.append(row + [0, g[j]])
    return eq, constraints


def elimination(rows):
    m = [list(map(Q, row)) for row in rows]
    for j in range(len(m)):
        pivot = next((i for i in range(j, len(m)) if m[i][j]), None)
        if pivot is None:
            return None
        m[j], m[pivot] = m[pivot], m[j]
        m[j] = [x / m[j][j] for x in m[j]]
        for i in range(len(m)):
            if i != j and m[i][j]:
                m[i] = [a - m[i][j] * b for a, b in zip(m[i], m[j])]
    return [row[-1] for row in m]


def exact(t, g):
    eq, ineq = lp(t, g)
    best = None
    for active in combinations(ineq, len(t)):
        v = elimination((eq, *active))
        if v is not None and all(sum(a * b for a, b in zip(row, v)) >= row[-1] for row in ineq):
            if best is None or v[-1] > best:
                best = v[-1]
    return best


def feasible(t, g):
    solved = joint(t, g)
    if solved is None:
        return None
    z, rates = solved
    assert min(rates) >= 0
    T = sum(a * b for a, b in zip(t, rates))
    assert T + sum(rates) == 1 and z == T + min(rates)
    assert all(T + a >= b for a, b in zip(rates, g))
    return z


def test_scan(rng):
    small = closed = 0
    for d, count in [(1, 5), (2, 150), (3, 100), (4, 20)]:
        for _ in range(count):
            t = [Q(rng.randrange(5), rng.randrange(1, 9)) for _ in range(d)]
            g = [Q(rng.randrange(9), 8) for _ in range(d)]
            assert feasible(t, g) == exact(t, g)
            small += 1
    for d in range(1, 19):
        for _ in range(95):
            t = [Q(rng.randrange(20), rng.randrange(1, 25)) for _ in range(d)]
            beta = Q(rng.randrange(10, 51), 10)
            j = rng.randrange(d)
            g = [Q(0)] * d
            g[j] = 1 / beta
            z, rates = single(t, j, beta)
            assert z == feasible(t, g)
            T = sum(a * b for a, b in zip(t, rates))
            assert z == T + min(rates) and T + rates[j] >= g[j] and T + sum(rates) == 1
            closed += 1
    print("exact LP", small, "closed forms", closed)


def scipy_test(rng, count):
    from scipy.optimize import linprog

    bins = [0, 0, 0]
    for _ in range(count):
        d = rng.randrange(2, 13)
        t = [Q(rng.randrange(6), rng.randrange(2, 30)) for _ in range(d)]
        g = [rng.choice([0, Q(1, 4), Q(2, 3), Q(3, 4), Q(9, 10), 1]) for _ in range(d)]
        eq, ineq = lp(t, g)
        obj = [0] * d + [-1]
        res = linprog(
            obj,
            [[-float(x) for x in r[:-1]] for r in ineq],
            [-float(r[-1]) for r in ineq],
            [list(map(float, eq[:-1]))],
            [eq[-1]],
            method="highs",
        )
        z = feasible(t, g)
        if z is None:
            assert res.status == 2
            bins[2] += 1
        else:
            assert res.success and abs(float(z) + res.fun) < 1e-8
            bins[int(z == 0)] += 1
    print("HiGHS finite, infinite, infeasible", bins)


def bound(costs, legal, betas, order=None):
    # Slow adversarial local assignments. Also verify the sorting shortcut.
    score = Q(1)
    for d in range(1, len(costs) + 1):
        for C in combinations(range(len(costs)), d):
            if legal(set(C)) or any(not legal(set(C) - {i}) for i in C):
                continue
            if any(costs[i][2] == costs[i][1] for i in C):
                continue
            t = [Q(f + h, c - h) for f, h, c in (costs[i] for i in C)]
            if order is not None:
                j = C.index(min(C, key=order.index))
                score = min(score, single(t, j, betas[0])[0])
                continue
            local = Q(1)
            for holes in product(range(d), repeat=len(betas)):
                g = [Q(0)] * d
                for j, beta in zip(holes, betas):
                    g[j] = max(g[j], 1 / Q(beta))
                z = feasible(t, g)
                assert z is not None
                local = min(local, z)
            g = sorted((1 / Q(b) for b in betas), reverse=True)
            assert local == feasible(sorted(t), (g + [0] * d)[:d])
            score = min(score, local)
    return score


def direct(S, i, victims, costs, legal):
    f, h, _ = costs[i]
    update = f + (h if i in S else 0)
    S.add(i)
    for v in victims:
        assert not legal(S) and v in S
        S.remove(v)
        update += costs[v][2]
    assert legal(S)
    return update


def prefixes(rng, count):
    audits = declines = cascading = 0
    for n in range(count):
        d = rng.randrange(2, 7)
        costs = []
        size = [rng.randint(1, 5) for _ in range(d)]
        for _ in size:
            h = rng.randrange(5)
            costs.append((rng.randrange(3), h, h + rng.randrange(16)))
        order = list(range(d))
        rng.shuffle(order)
        cap = rng.randrange(1, d)
        budget = rng.randrange(1, sum(size))
        bad = [set(rng.sample(range(d), rng.randrange(1, d + 1))) for _ in range(d)]

        def legal(S):
            if n % 3 == 0:
                return len(S) <= cap
            if n % 3 == 1:
                return sum(size[x] for x in S) <= budget
            return not any(A <= set(S) for A in bad)

        b = rng.choice([Q(1), Q(9, 8), Q(7, 4), Q(7, 2)])
        betas = [b] if n % 2 or n % 3 == 0 else [Q(3, 2), Q(3)]
        if n % 3 == 0:
            alg = Priority(costs, cap, b, order)
            inv = bound(costs, legal, betas, order)
        else:
            alg = Guarded(costs, legal, betas)
            inv = bound(costs, legal, betas)
        reserve = Reserve(costs, legal, b)
        states = [set() for _ in range(2 + len(betas))]
        charges = [0] * len(states)
        trace = []
        for _ in range(15):
            i = rng.randrange(d)
            trace.append(i)
            for j in range(2, len(states)):
                pending = states[j] | {i}
                victims = []
                while not legal(pending):
                    v = (
                        min(pending, key=order.index)
                        if n % 3 == 0
                        else rng.choice(sorted(pending))
                    )
                    victims.append(v)
                    pending.remove(v)
                charges[j] += direct(states[j], i, victims, costs, legal)
            v = alg.request(i) if n % 3 == 0 else alg.request(i, states[2:])
            cascading += int(len(v) > 1)
            charges[0] += direct(states[0], i, v, costs, legal)
            assert states[0] == set(alg.z)
            proposals = sorted(states[1] | {i})
            rng.shuffle(proposals)
            v = reserve.request(i, states[2], proposals)
            charges[1] += direct(states[1], i, v, costs, legal)
            assert states[1] == reserve.present
            total = [p + sum(costs[x][2] for x in S) for p, S in zip(charges, states)]
            assert total[1] == reserve.charge and total[2] == reserve.ref_charge
            assert (
                total[1] + sum(costs[x][2] - costs[x][1] for x in states[2] - states[1])
                <= b * total[2]
            )
            assert all(total[0] <= b0 * p for b0, p in zip(betas, total[2:]))
            assert inv * total[0] <= optimum(trace, costs, legal)[0]
            audits += 1
        declines += reserve.vetoes
    print("prefixes", audits, "multiple evictions", cascading, "vetoes", declines)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    ap = ArgumentParser()
    ap.add_argument("--scipy", type=int, default=0)
    args = ap.parse_args()
    test_scan(Random(280503))
    prefixes(Random(305008), 1500)
    if args.scipy:
        scipy_test(Random(402003), args.scipy)
