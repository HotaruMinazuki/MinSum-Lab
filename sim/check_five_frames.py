"""Independent partition DP and unrestricted redundant-cover cross-checks."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from random import Random
import json

from sim.action_game import union
from sim.check_full_quote import dp as all_covers
from sim.five_frames import FiveFrame, bracket, scope, sufficient

UNIT = 16


@lru_cache(None)
def options(blocks, old, new):
    edges = []
    take = old
    while True:
        added = take | new
        rest = [b & ~take for b in blocks if b & ~take]
        if added:
            rest.append(added)
        edges.append((added, tuple(sorted(rest))))
        if not take:
            break
        take = (take - 1) & old
    return edges


def trimmed(seq):
    # A virtual file keeps only keys for which it is the chosen host.
    last = {(): 0}
    old = 0
    for new, tab in seq:
        cur = {}
        for blocks, val in last.items():
            for added, state in options(blocks, old, new):
                p = val + tab[added] + UNIT * len(state)
                if state not in cur or p < cur[state]:
                    cur[state] = p
        last = cur
        old |= new
        yield min(last.values())


def trial(cap, seq, c):
    opt = list(trimmed(seq))
    if sum(bool(v) for v, _ in seq) <= 3:
        assert opt == list(all_covers(seq))
        c["unrestricted_dp_traces"] += 1
    policy = FiveFrame(Q(cap, UNIT))
    files = ()
    total = 0
    U = 0
    for (new, tab), bound in zip(seq, opt, strict=True):
        U |= new
        prev = files
        files = policy.step(new, [Q(v, UNIT) for v in tab])
        assert union(files) == U
        assert sum(x.bit_count() for x in files) == U.bit_count()
        total += sum(tab[f] for f in files if f not in prev) + UNIT * len(files)
        assert total <= (1 + policy.x) * bound, (cap, seq, files, total, bound)
        c["prefixes"] += 1
        if not policy.small and policy.paid:
            c[f"reach_{len(policy.paid) + 1}"] += 1
            c[policy.mode] += 1
            if len(policy.paid) == 3 and policy.mode == "three":
                c["three_defer_new" if new else "three_defer_quiet"] += 1
    c["traces"] += 1


def quotes(w, weights, maximum):
    return [
        min(
            w,
            sum(a for i, a in enumerate(weights) if s >> i & 1)
            + max([0] + [a for i, a in enumerate(maximum) if s >> i & 1]),
        )
        for s in range(1 << len(weights))
    ]


def run():
    c = Counter()
    rng = Random(725492)
    for w in (16, 32, 58, 62, 63, 64, 68, 72, 73, 75, 78, 80, 84, 85, 86, 88, 90, 92, 94, 95):
        for _ in range(16):
            a = []
            b = []
            seq = []
            for t in range(8):
                new = 0
                if t in (0, 1, 2):
                    new = 1 << t
                    a.append(w if t == 0 else rng.choice([0, 1, rng.randrange(1, w // 2 + 1)]))
                    b.append(0 if t == 0 else rng.randint(0, 6))
                if t >= 2 and rng.randrange(5) == 0:
                    a = [rng.randint(0, v) if rng.randrange(2) else v for v in a]
                    b = [rng.randint(0, v) for v in b]
                seq.append((new, quotes(w, a, b)))
            trial(w, seq, c)
        if w < 63:
            continue
        for _ in range(32):
            seq = []
            a = []
            b = []
            for t in range(10):
                new = 0
                if t <= 1 or (len(a) < 6 and rng.randrange(3) != 0):
                    new = 1 << len(a)
                    a.append(
                        w if not t else rng.choice((0, 0, 1, 3, 6, 10, 15, 18, 21, 23, 28))
                    )
                    b.append(rng.randint(0, 3))
                if t >= 2 and rng.randrange(5) == 0:
                    a = [v if rng.randrange(3) else rng.randrange(v + 1) for v in a]
                    b = [rng.randint(0, v) for v in b]
                seq.append((new, quotes(w, a, b)))
            trial(w, seq, c)
    # Deliberately produce the two exceptional decisions at frame 2.
    for v in range(17, 30):
        for third in (None, 0, 1, 4):
            for decay in (0, 10, 22):
                seq = []
                a = []
                for t, price in enumerate([95, v, 0, third, None, None]):
                    new = 0
                    if price is not None:
                        new = 1 << len(a)
                        a.append(price)
                    if t == 3:
                        a[1] = max(a[1] - decay, 0)
                    seq.append((new, quotes(95, a, [0] * len(a))))
                trial(95, seq, c)
    assert all(c[k] for k in ("premium", "three_defer_new", "three_defer_quiet", "reach_5"))
    values = {}
    for s in ("1", "2", "3", "3.87", "4", "4.5", "4.6", "5", "5.5", "5.9", "5.95853"):
        W = Q(s)
        lo, hi = bracket(W)
        assert scope(W) and (W <= 1 or not sufficient(W, lo)) and sufficient(W, hi)
        values[s] = str((1 + hi) * 10**14 // 1)
    assert not scope(Q("5.95854"))
    return dict(checks=dict(c), scale=10**14, ratio_ceiling=values)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == data
