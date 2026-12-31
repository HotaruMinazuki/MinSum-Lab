"""Exact lower certificates and piecewise checks for the equal mass game."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random

from . import cover_dp, opt_cost, run
from .equal_wait import EqualWait
from .two_arrivals import ThirdArrival

# F = instant full file, D = first such file appears on a later day.
# Each tuple is (multiplicity, count of files to retain before appending).
DUAL = {
    "FF": [(17, (0, 1, 2))],
    "DF": [(17, (0, 0, 1))],
    "DD": [(5, (0, 0, 1)), (5, (0, 1, 0)), (7, (0, 0, 0))],
    "FDF": [(17, (0, 1, 0, 1))],
    "FDDF": [(17, (0, 1, 0, 0, 1))],
    "FDDD": [(5, (0, 1, 0, 0, 1)), (5, (0, 1, 0, 1, 0)),
             (5, (0, 1, 1, 0, 0)), (2, (0, 1, 0, 0, 0))],
}


def certificates():
    for tail in product("DF", repeat=4):
        assert sum("".join(tail).startswith(prefix) for prefix in DUAL) == 1
    results = {}
    for pref, trees in DUAL.items():
        days = "F"+pref
        n = len(days)
        online = n*(n+1)//2 + days.count("D")
        assert sum(m for m, _ in trees) == 17
        writes, reads = 0, [0]*n
        for m, keep in trees:
            stack = []
            assert len(keep) == n
            for i, k in enumerate(keep):
                assert 0 <= k <= len(stack)
                new = 1 + sum(stack[k:])
                stack[k:] = [new]
                assert sum(stack) == i+1
                writes += m*new
                reads[i] += m*len(stack)
        assert writes <= 11*online
        assert all(r <= 22 for r, y in zip(reads, days) if y == "D")
        results[pref] = [online, writes, reads]
    return results


def point(special, n, u, v, t, s):
    g = n+u
    if special:
        assert n == 2 and t < 1
        h = min(2-t, g-1)
        d = max(F(g, 2), g-h)
        delta = F(1, 4) if u and not v else 0
    else:
        assert t < n
        h = min(u, n-t)
        d = g-h
        delta = F(1, 3) if u and not v and 2*t < 1 else 0
    assert F(0) <= delta <= min(d, h)
    base = u+v+2*t
    off = 2*int(special) + base + min(3*s, h+2*s, g+s)
    alg = 3*int(special) + base + 3*s
    if s >= delta:
        alg += u + delta-s
    if s >= d:
        alg += g+v + d-s
    slack = 17*off-11*alg
    if special:
        needed = sum(range(max(0, 6-g-v))) if s >= d else 0
    else:
        needed = -max(0, 5-n) if s >= d and (u or v) else 0
    assert slack >= needed, (special, n, u, v, t, s, slack, needed)
    return d, h, delta


def checks():
    cnt, events = Counter(), Counter()
    for n, u, v, special in product(range(2, 23), range(2), range(2), (False, True)):
        if special and n != 2:
            continue
        end = 1 if special else n
        for t in sorted({F(j*end, 17) for j in range(17)} |
                        {F(1, 2), end-F(1, 500), end-1, F(499, 1000)}):
            d, h, delta = point(special, n, u, v, t, 0)
            for s in {0, delta/2, delta, h, d, d+1, d-F(1, 1000), F(n+u, 2)}:
                point(special, n, u, v, t, s)
                cnt["piece_checks"] += 1
    def inspect(xs, arbitrary=False):
        alg = EqualWait()
        try:
            a = run(xs, alg)
        except ThirdArrival:
            cnt["outside_game"] += 1
            return
        o = opt_cost(xs)
        if arbitrary:
            assert cover_dp(xs).cost == o
            cnt["arbitrary_cover_dp"] += 1
        assert 11*a.cost <= 17*o, (xs, a.cost, o)
        cnt["legal_traces"] += 1
        cnt["frames"] += len(xs)
        events.update(e for _, e in alg.events)
    for w in (F(1, 3), F(5, 2), 7):
        for xs in product((None, 0, w), repeat=6):
            inspect(xs, sum(x is not None for x in xs) <= 3)
    rng = Random(74021)
    for _ in range(1800):
        w = F(rng.randint(1, 44), rng.randint(1, 5))
        xs = []
        for _ in range(rng.randint(2, 12)):
            xs.append(rng.choice((w, 0, (w/3, 2*w/3))))
            xs.extend([None]*rng.randrange(15))
        inspect(xs)
    assert min(events[k] for k in ("special-defer", "ordinary-defer", "early-zero",
                                    "special-two", "ordinary-two", "special-one")) > 0
    return {"lower": certificates(), "counts": dict(cnt), "modes": dict(events)}


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    result = checks()
    p = Path(__file__).with_name("logs")/"equal_wait.json"
    if parser.parse_args().save:
        p.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n",
                     encoding="utf8", newline="\n")
    else:
        assert result == json.loads(p.read_text(encoding="utf8"))
    print(result)


if __name__ == "__main__":
    main()
