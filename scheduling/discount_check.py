"""Exact certificate for discount_lower.md. Python standard library only."""

from fractions import Fraction as Q
from itertools import combinations, product


R = Q("1.8012")
X = R - 1
A, B, C, D, E = map(Q, ("0.04411", "0.21221", "0.36502", "0.36150", "0.45091"))
GAIN = Q("0.0002")
ROUNDS, REPEATS, SCALE, TIMEOUT = 5000, 1000, 10**10, 100
ROWS = ((A, 0, A), (B, A, A + B), (C, A + B, A + B + C - D), (E, D, 0))


def row(i):
    return ROWS[min(i, 4) - 1]


def threshold(i):
    assert i >= 2
    w = row(i)[0]
    return (w - (A if i <= 3 else 0) * R) / ((2 if i == 2 else 3) * R - 3)


def check_bounds():
    g = Q(0)
    limits = []
    for i in range(1, 5):
        w, y, u = row(i)
        old = 1 - u
        start = g - X * w
        assert start + old > Q("0.28")
        assert start - R * (y + old) + (2 - R) * TIMEOUT > 16
        if i >= 2:
            t = threshold(i)
            assert 0 < t < TIMEOUT
            for s in (0, t):
                charge = (A if i <= 3 else 0) + (2 if i == 2 else 3) * s
                assert w + 3 * s >= R * charge
            h0 = g + (1 - X) * w - X * y + (4 - 2 * R) * old
            h1 = h0 + w + y + t - old
            for h, z, bound in ((3, 0, h0), (2, old, h0), (2, w + y + t, h1)):
                p = 2 - h / R
                assert 0 <= p <= 1 and R * (2 - p) == h
                assert start + old + w + y - R * (y + p * old) + z == bound
                assert bound > GAIN
            limits.append((i, str(h0), str(h1)))
        g = start + y
    increment = D - X * E
    assert increment > GAIN and g + (REPEATS - 1) * increment > Q("0.03")
    n = 1 + ROUNDS * (3 + REPEATS)
    slack = ROUNDS * GAIN - X - (4 * R + 6) * n / SCALE
    assert slack > Q("0.19")
    return limits, str(increment), str(slack)


# Record 0 is the permanent record. Records -1, -2 represent dead history.
def instance(n):
    records = {(0, 0): (1, 0), (-1, 0): (0, 0), (-2, 0): (0, 0)}
    for j in range(1, n + 1):
        if j <= 2:
            w = row(j)[0]
            records[j, 0] = (w, w)
        else:
            records[j, 0] = (D, 0)
            extra = row(j)[0] - D
            records[j, 1] = (extra, extra if j == 3 else 0)
    return records


def snapshot(records, i):
    history = {a for a in records if a[0] <= i}
    alive = {
        a for a in history if 0 < a[0] == i or (0 < a[0] < i and (i <= 3 or a == (i - 1, 0)))
    }
    return history, alive


def check_prices():
    # Exhaust the first five snapshots, including all dead records born this round.
    records = {a: v for a, v in instance(5).items() if a[0] >= 0}
    previous = [0, SCALE]
    pairs = 0
    for i in range(1, 6):
        history, alive = snapshot(records, i)
        items = sorted(history)
        assert items[0] == (0, 0)
        w, y, u = row(i)
        assert sum(records[a][0] for a in alive) == y + w
        assert sum(records[a][1] for a in alive) == u
        prices = []
        for mask in range(1 << len(items)):
            has_old = mask & 1
            cost = has_old
            for k, a in enumerate(items):
                if a in alive and mask & (1 << k):
                    weight, discount = records[a]
                    assert 0 <= discount <= weight
                    cost += weight - has_old * discount
            assert cost >= 0 and (cost * SCALE).denominator == 1
            prices.append(int(cost * SCALE))
        assert all(prices[m] <= p for m, p in enumerate(previous))
        for s, ps in enumerate(prices):
            for t, pt in enumerate(prices):
                assert ps <= prices[s | t] <= ps + pt
                pairs += 1
        previous = prices
    return pairs


def check_path(records, last, delays, mode, together):
    old = (0, 0)
    old_file = frozenset({old, (-1, 0)})
    previous = {old_file, frozenset({(-2, 0)})}
    if together:
        old_file |= {(-2, 0)}
        previous = {old_file}
    merge_early = bool(delays.intersection({2, 3}))
    for i in range(1, last + 1):
        w, y, u = row(i)
        history, alive = snapshot(records, i)
        dead = history - alive - {old}
        fresh = {a for a in history if a[0] == i}
        expected = w
        if i == last and mode in ("local", "all"):
            current = (
                {frozenset(history)}
                if mode == "all"
                else {old_file, frozenset(history - {old})}
            )
            expected += y + (1 - u if mode == "all" else 0)
            assert len(current) == (1 if mode == "all" else 2)
        elif i == 2 and merge_early:
            current = {old_file, frozenset(history - {old})}
            expected += A
        else:
            current = {old_file, frozenset(fresh | dead)}
            current.update(f for f in previous if f.intersection(alive))
        assert set().union(*current) == history and len(current) <= 4
        if i in delays:
            assert len(current) <= (2 if i == 2 else 3)
        actual = sum(
            int(old in f)
            + sum(records[a][0] - (old in f) * records[a][1] for a in f.intersection(alive))
            for f in current - previous
        )
        assert actual == expected
        previous = current


def check_paths():
    records = instance(6)
    paths = 0
    for last in range(1, 7):
        for k in range(last):
            for delay_tuple in combinations(range(2, last), k):
                for mode, together in product(("fresh", "local", "all"), (False, True)):
                    check_path(records, last, set(delay_tuple), mode, together)
                    paths += 1
    return paths


if __name__ == "__main__":
    limits, increment, slack = check_bounds()
    print("i, H_i, J_i:", limits)
    print("steady increment:", increment, "global slack above:", slack)
    print("price pairs:", check_prices(), "comparator paths:", check_paths())
