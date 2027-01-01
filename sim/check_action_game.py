"""Independent finite checks of the reductions in research/FINITE_ACTIONS.md."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
import json
from pathlib import Path
from random import Random

from sim.action_game import Lazy, RoundPrices, Stamps, bounds, reports, uniform_scripts, union


@lru_cache(None)
def covers(n):
    size = (1 << n) - 1
    out = []
    for pat in range(1 << size):
        s = frozenset(i for i in range(1, size + 1) if pat >> (i - 1) & 1)
        if union(s) == size:
            out.append(s)
    return tuple(out)


def run_path(virtual, prices, ctr):
    real = Lazy()
    x = y = births = made = last = 0
    old = prev = frozenset()
    for v, p in zip(virtual, prices, strict=True):
        mask = len(p) - 1
        new = mask ^ last
        f = real.step(new, v)
        x += sum(p[j] for j in v - prev)
        y += sum(p[j] for j in f - old)
        assert len(f) <= len(v) and not (f - old and len(f - old) > 1)
        assert x >= y and union(f) == mask
        births += bool(new)
        made += len(f - old)
        assert made <= 2 * births - 1 and len(f) <= births
        if new:
            assert len(f) <= len(old) + 1
        elif f != old:
            assert len(f) < len(old)
            ctr["silent_transfers"] += 1
        if not new and len(v) > len(old):
            ctr["skipped_growth"] += 1
        if not new and len(v) < len(old) and f == frozenset([mask]):
            ctr["silent_full"] += 1
        last = mask
        prev, old = v, f
        ctr["path_prefixes"] += 1


def paths(rng, ctr):
    for v in product(covers(1), *(covers(2) for _ in range(6))):
        tabs = [[0, 9]] + [[0, 9 - j, 8 - j, 10 - j] for j in range(6)]
        run_path(v, tabs, ctr)
        ctr["exhaustive_paths"] += 1
    for i in range(700):
        frames = []
        tabs = []
        for n in range(1, 4):
            order = covers(n)
            for _ in range(rng.randrange(2, 7)):
                frames.append(rng.choice(order))
                # A file pays only for its latest version of each key.
                weights = [(j + 1) * (25 - len(frames)) for j in range(n)]
                table = []
                for s in range(1 << n):
                    head = {}
                    for j in range(n):
                        if s >> j & 1:
                            head[j % 2 if i % 2 else 0] = weights[j] if j % 2 == 0 else 0
                    table.append(sum(head.values()))
                tabs.append(table)
        run_path(frames, tabs, ctr)
        ctr["version_paths"] += 1


def check_clock(ctr):
    dates = [Q(1, 27), Q(1, 26), Q(1, 25), Q(1, 24), Q(1, 5), Q(1), Q(31, 30)]
    for seq in permutations(dates):
        st = Stamps(len(seq), Q(1, 5))
        for x in seq:
            st.at(x)
        last = Q(0)
        for y in dates:
            i, j = st.at(last), st.at(y)
            assert i < j
            assert abs(st.delta * j / st.width - y) < st.delta
            for a in (0, 1, 3, 5, 6):
                u = last + (y - last) * a / 7
                k = st.sample(last, u)
                assert i <= k < j
                assert abs(u - st.delta * k / st.width) <= 2 * st.delta
                ctr["clock_samples"] += 1
            last = y
        ctr["announcements"] += 1


def check_prices(rng, ctr):
    for t in range(120):
        k = rng.choice([1, 2, 4, 7, 17])
        box = RoundPrices(k)
        past = [Q(0)]
        seen = 0
        w = []
        for n in range(1, 5):
            w.append(rng.randrange(0, 100))
            for j in range(15):
                if j:
                    w = [max(0, v - rng.randrange(8)) for v in w]
                p = [sum(w[i] for i in range(n) if s >> i & 1) for s in range(1 << n)]
                if t % 2:
                    # Max singleton is also monotone subadditive.
                    p = [
                        max([0] + [w[i] for i in range(n) if s >> i & 1]) for s in range(1 << n)
                    ]
                q = box.step(p)
                seen += q != past
                for a, y in enumerate(q):
                    assert p[a] <= y <= p[a] + box.births / k
                    if a < len(past):
                        assert y <= past[a]
                    for b, z in enumerate(q):
                        assert max(y, z) <= q[a | b] <= y + z
                        ctr["price_pairs"] += 1
                past = q
        assert seen <= reports(4, k)
        ctr["price_traces"] += 1


def check_words(rng, ctr):
    for _ in range(300):
        data = {}
        d = rng.randrange(1, 40)
        for _ in range(d):
            u = rng.randrange(1, 5)
            word = tuple(rng.randrange(20) for _ in range(u))
            times = tuple(sorted(rng.sample(range(1, 15), u - 1)))
            data.setdefault(word, []).append((Q(1, d), times))
        m = rng.randrange(1, 100)
        out = uniform_scripts(data, m)
        for w, z in out:
            assert all(a < b for a, b in zip(z, z[1:]))
        for w, v in data.items():
            zz = [z for a, z in out if a == w]
            assert abs(len(zz) - m * sum(p for p, t in v)) < 1
            for j in range(len(w) - 1):
                for s in range(16):
                    p = sum(p for p, z in v if z[j] <= s)
                    assert abs(sum(z[j] <= s for z in zz) - m * p) < 2
                    ctr["cdf_tests"] += 1
        ctr["mixtures"] += 1
    assert bounds(2, 3, 17) > 0


def run():
    rng = Random(896607)
    ctr = Counter()
    assert len(covers(2)) == 5 and len(covers(3)) == 109
    paths(rng, ctr)
    check_clock(ctr)
    check_prices(rng, ctr)
    check_words(rng, ctr)
    return dict(ctr)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    expected = Path(__file__).with_suffix(".json")
    assert json.loads(expected.read_text(encoding="utf8")) == data
