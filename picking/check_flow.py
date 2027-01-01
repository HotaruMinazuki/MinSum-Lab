"""Cross-check interval flow against both a direct fee DP and physical eviction replay."""

from itertools import product
from random import Random

from .flow import offline
from .stable import Stable, optimum


def enumerate_states(events, k):
    states = {frozenset(): 0}
    for t, (label, f, h, c) in enumerate(events):
        nxt = {}
        for state, cost in states.items():
            rest = frozenset(s for s in state if events[s][0] != label)
            paid = cost + f + (h if state != rest else 0)
            all_ids = rest | {t}
            for v in all_ids if len(all_ids) > k else [None]:
                target = all_ids - {v}
                price = paid + (events[v][3] if v is not None else 0)
                if target not in nxt or nxt[target] > price:
                    nxt[target] = price
        states = nxt
    return min(x + sum(events[t][3] for t in S) for S, x in states.items())


def replay(events, k, plan):
    pending = {}
    total = 0
    assert len(plan) == len(events) + 1
    for t, (lab, f, h, c) in enumerate(events):
        total += f + (h if lab in pending else 0)
        pending[lab] = c
        assert len(plan[t]) == int(len(pending) > k)
        for v in plan[t]:
            total += pending.pop(v)
    assert set(pending) == set(plan[-1])
    return total + sum(pending.values())


def check():
    count = 0
    for length in range(7):
        for trace in product(range(3), repeat=length):
            costs = ((4, 2, 11), (2, 5, 5), (3, 2, 6))
            events = tuple((i, *costs[i]) for i in trace)
            for k in range(4):
                legal = lambda S: len(S) <= k
                p, choices = offline(events, k)
                direct, order = optimum(trace, costs, legal)
                assert p == direct == replay(events, k, choices) == replay(events, k, order)
                alg = Stable(costs, legal)
                picks = [alg.request(i) for i in trace] + [tuple(alg.z)]
                assert p <= replay(events, k, picks) <= (k + 1) * p
                count += 1
    rng = Random(872)
    for _ in range(4000):
        k = rng.randrange(6)
        events = tuple(
            (rng.randrange(7), rng.randrange(7), rng.randrange(9), rng.randrange(8, 25))
            for _ in range(rng.randrange(24))
        )
        p, choices = offline(events, k)
        assert p == enumerate_states(events, k) == replay(events, k, choices)
    print(count, "fixed and 4000 variable traces with capacities")
    try:
        offline([(0, 0, 0, 1), (0, 0, 2, 3)], 1)
    except ValueError:
        pass
    else:
        raise AssertionError("should reject negative saving")
    events = tuple((rng.randrange(1024), 4, 4, rng.randrange(20, 180)) for _ in range(25000))
    p, choices = offline(events, 24)
    assert p == replay(events, 24, choices)
    print("long replay", len(events), 24, p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()
