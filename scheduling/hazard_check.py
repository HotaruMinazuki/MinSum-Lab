"""Rational audit for the randomized Min-Sum input law in hazard_lower.md."""
import json
from fractions import Fraction as Q
from pathlib import Path

from affine_check import exp_bounds, probability_and_moment, check_saving_recurrence


C, D = Q(251, 200), Q(2, 5)
M, N, CAP = 320, 10**7, 20


def split_checks():
    # Arbitrary overlapping, redundant covers, including full sets coexisting
    # with smaller retained files. W is minimized by a direct transition.
    def covers(n):
        end = (1 << n)-1
        for k in range(1 << end):
            files = frozenset(x for x in range(1, end+1) if k & (1 << (x-1)))
            mask = 0
            for x in files:
                mask |= x
            if mask == end:
                yield files
    left, right = list(covers(2)), list(covers(3))
    checks = 0
    for old in (50, 55, 60):
        for first in (3, 19, old//2):
            weights = (first, old-first, 100-old)
            price = [sum(w for j,w in enumerate(weights) if x >> j & 1) for x in range(8)]
            gap = {h: 100-max(price[x] for x in h) for h in right}
            for p in left:
                missing = old-max(price[x] for x in p)
                for q in right:
                    u = sum(price[x] for x in q-p)-weights[2]
                    if 7 in q:
                        assert u >= old
                        continue
                    for h in right:
                        w = sum(price[x] for x in h-q)
                        # D_i=D_j=1/5. Multiply normalized costs by 100*old.
                        z = 100*u+old*(w+min(20, gap[h]))
                        for disc in (0, 40):
                            bill = z+old*(80-disc)*(len(h)-1)
                            if u < missing:
                                assert bill >= 100*old
                            else:
                                assert bill >= (100-disc)*old+min(20*old, 100*missing)
                            checks += 1
    return checks


def main():
    rows = json.loads(Path(__file__).with_name("hazard.json").read_text(encoding="ascii"))
    G = [[Q(x, 10**8) for x in line] for _, _, line, _ in rows]
    losses = []
    terminal = []
    for (_, cut, _, _), (a, b, d, e, f) in zip(rows, G, strict=True):
        assert 0 <= cut <= 34 and C+b >= 0 and d >= 0 and e >= 0
        low, high = exp_bounds(2*cut)
        lo, hi = D*(1-high), D*(1-low)
        assert 0 <= lo <= hi <= Q(1, 5)
        losses.append((lo, hi))
        terminal.append(a+max(0,b+d+e)+max(f,0)+(C-1)*hi)
    assert losses[0] == (0, 0) and G[0][0] == 0
    floors = []
    transitions = 0
    for k, (numerator, cut, _, policy) in enumerate(rows):
        r = Q(numerator, 1000)
        assert Q(1,2) <= r <= Q(3,5)
        # Coefficients of 1, h, u, v, z, X.
        candidates = [
            (0, 0, 0, 0, 0, 0), (r, -r, 0, 0, 0, -1),
            (r, -r, r, 0, 0, -2), (0, -r, r, 0, r, -1),
            (r, -r, 0, r, 0, -3),
        ]
        gap = [-t for t in G[k]]
        gap[0] += 1+(1-C)/r-C*r
        pos, x_high = 0, Q(0)
        for length, j, s, l, t in policy:
            assert length > 0 and 0 <= j < len(rows)
            assert 0 <= s < 5 and 0 <= l < 2 and 0 <= t < 3
            transitions += 1
            a, b, d, e, f = G[j]
            q = [(C+b)*h1+d*u1+e*v1 for h1, u1, v1 in
                 zip(candidates[s], candidates[l], candidates[t], strict=True)]
            # The correction 2C-3 is negative. X always has a nonpositive coefficient.
            q[0] += a+r*f+(2*C-3)*losses[j][1]
            assert q[5] <= 0
            for _ in range(length):
                assert pos <= 50
                disc = D if pos < cut else 0
                rate_high = 1-disc-losses[j][0]
                assert Q(2,5) <= rate_high <= 1
                mass, moment = probability_and_moment(2*pos, min(2*pos+2, 101))
                # On a bin starting at y, X(Y) = X(y) + rate*(Y-y).
                dx = moment[1]-Q(pos,50)*mass[0]
                x_mass = x_high*mass[1]+rate_high*dx
                assert dx >= 0
                for h in range(5):
                    gap[h] += q[h]*mass[q[h] < 0]
                gap[0] += q[5]*x_mass
                x_high += rate_high/50
                pos += 1
        assert pos == 51
        floors.append(gap[0]+sum(min(0, x) for x in gap[1:]))
    floor = min(floors)
    assert floor > Q(128,100000), float(floor)
    assert max(terminal) < Q(7,50), float(max(terminal))
    # Initial record, terminal potential, tail cut and rounding to queries.
    net = (1-C)-C/N+M*(Q(128,100000)-Q(2,2**CAP)-10*C/N)-Q(7,50)
    assert net > 0
    return {"target": str(C), "states": len(rows), "transitions": transitions,
            "bins": len(rows)*51, "minimum_slack": str(floor),
            "floor_in_millionths": int(10**6*floor),
            "terminal_bound_in_millionths": int(10**6*max(terminal))+1,
            "finite_margin": str(net), "cover_checks": split_checks(),
            "offline_checks": check_saving_recurrence()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(json.dumps(main(), indent=2))
