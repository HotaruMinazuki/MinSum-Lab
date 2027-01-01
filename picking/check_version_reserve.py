"""Endpoint game with prices that change at every version.

The next update flips that label's type bit for both policies. A hit uses
the retiring type. A destage uses the currently installed type, including
a bypass in the same update. Scaled costs already include beta for M.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def price(rng, strong):
    # F and h consist of the X upper and beta-scaled M lower endpoint.
    f = rng.randrange(1, 9)
    sigma = rng.randrange(4)
    h = rng.randrange(1, 9)
    k = rng.randrange(h, 11)
    v = k + sigma
    c = max(8 if not strong else 15, v + 1) + rng.randrange(4)
    z = c + rng.randrange(4)
    return f, f + sigma, h, k, c, z


def audit(n, cap, rng, strong, stats):
    labels = tuple(range(n))
    possible = [frozenset(c) for k in range(cap + 1) for c in combinations(labels, k)]
    table = [[price(rng, strong) for _ in range(2)] for _ in labels]
    states = [
        (s, m, t)
        for s, m in product(possible, repeat=2)
        if s == m or len(s) == len(m) == cap
        for t in range(1 << n)
    ]
    index = {state: i for i, state in enumerate(states)}

    def prices(t):
        return [table[x][(t >> x) & 1] for x in labels]

    def actions(s, x, old, new, ref):
        held = s | {x}
        spent = old[x][ref] + (x in s) * old[x][2 + ref]
        if len(held) > cap:
            for y in held:
                yield held - {y}, spent + new[y][4 + ref]
        else:
            yield held, spent

    transitions = []
    stop = []
    formula = []
    for s, m, t in states:
        old = prices(t)
        stop.append(max(0, sum(old[i][4] for i in s) - sum(old[i][5] for i in m)))
        u = sorted(old[i][4] for i in s - m)
        v = sorted(old[j][3] + old[j][1] - old[j][0] for j in m - s)
        w = max(sum(u[:r]) - sum(v[:r]) for r in range(len(u) + 1))
        if strong:
            assert w == sum(u) - sum(v)
        formula.append(w)
        stats["interior"] += w > 0 and w > sum(u) - sum(v)
        choices = []
        for x in labels:
            tt = t ^ (1 << x)
            new = prices(tt)
            for mm, pm in actions(m, x, old, new, 1):
                moves = []
                for ss, px in actions(s, x, old, new, 0):
                    moves.append((index[ss, mm, tt], px - pm))
                    stats["edges"] += 1
                choices.append(moves)
        transitions.append(choices)

    w = stop[:]
    nsteps = 0
    while True:
        nsteps += 1
        result = [
            max(last, max(min(delta + w[j] for j, delta in moves) for moves in choices))
            for last, choices in zip(stop, transitions)
        ]
        assert all(u <= v <= q for u, v, q in zip(w, result, formula))
        if w == result:
            break
        w = result
    assert w == formula
    stats["max_rounds"] = max(stats["max_rounds"], nsteps)
    stats["states"] += len(states)
    stats["games"] += 1


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = Random(174452)
    stats = Counter()
    for t in range(36):
        n = rng.randrange(3, 5)
        audit(n, rng.randrange(1, n), rng, t % 3 == 0, stats)
    assert stats["interior"]
    print(dict(stats))


if __name__ == "__main__":
    main()
