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


def check():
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
