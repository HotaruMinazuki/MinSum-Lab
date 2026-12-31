"""Local certificate for branching on the first delayed joint file."""
from fractions import Fraction as F

r, d = F("1.7925"), F(".77")
a, b, t, u, U, V, k, l = [F(s) for s in
    "0.079321 0.295643 0.274447 0.482074 0.451847 0.358101 0.451838 0.358115".split()]


def step(g, w, y, threshold):
    base = g-(r-1)*w
    h = base+4-2*r+w-(r-1)*y
    assert threshold > 0 and base+1+y > d
    assert min(h, h+w+y+threshold-1) > F(3, 100000)
    return base+y


def replay():
    """Check actual version sets around the decision and two ordinary steps."""
    from collections import Counter
    from .overwrite_check import witness
    counts = Counter()
    for delayed in (False, True):
        third = U if delayed else u
        prices = {0: F(1), 1: a, 2: V-a, 3: a+b-V,
                  4: l, 5: third-l, 6: l, 7: k-l, 8: l, 9: k-l}
        w = [0, a, b, third, k, k]
        y = [0, 0, a, V if delayed else a+b, l, l]
        live, frames = set(), []
        for i, birth in enumerate(({1}, {2, 3}, {4, 5}, {6, 7}, {8, 9}), 1):
            erased = set()
            if i == 3 and delayed:
                erased = {3}
            if i >= 4:
                erased = live-{2*i-4}
            live = live - erased
            assert sum(prices[j] for j in live) == y[i]
            assert sum(prices[j] for j in birth) == w[i]
            live = live | birth
            frames.append((birth, erased, live))
        for end in range(3, 6):
            for join in ([True] if delayed else [False, True]):
                for mode in ("stop", "split", "full"):
                    reads = witness(prices, frames, w, y, end, mode, join, counts)
                    if join:
                        assert reads[2] == 2
                        if end > 3:
                            assert reads[3] <= 3
                    if end >= 4:
                        assert reads[end] <= 3
    assert counts["literal_offline_paths"] == 27
    print("Replayed 27 offline paths")


def check():
    replay()
    assert a < V < a+b and 0 < l < min(k, u, U)
    assert 1-(r-1)*a > d
    g = step(-(r-1)*a, b, a, t)
    delta = b-r*a-(2*r-3)*t
    assert delta < 0
    for w, y, extra, toll in [(u, a+b, 0, a), (U, V, delta, 0)]:
        h = step(g+extra, w, y, (w-r*toll)/(3*r-3))
        j = step(h, k, l, k/(3*r-3))
        assert j-h > F(3, 100000) and h+40000*(j-h) > d
        for i in (2, 3):
            weights = [1, i*a, i*b, i*u, i*U, i*k]
            assert max(weights) < F("6.31")*min(weights)
    assert 26000*F(3, 100000) > d
    p = 2-2/r
    assert 6-3*r > F(".1")
    for i in (2, 3):
        assert 2*i+i-2-r*(2*i-2+p)+p*d*i > F(".1")
    print("OK: r =", r, "delay correction =", delta, "spread < 6.31")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
