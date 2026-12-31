"""Check all local inequalities of the constant-price alphabet construction."""
from fractions import Fraction as F


def check():
    r, d = F(89607, 50000), F(77, 100)
    w = [F(v, 10**8) for v in [0, 7743195, 29699628, 48139454, 45189000]]
    y = [0, 0, w[1], w[1]+w[2], F(357964, 10**6)]
    assert 0 < y[4] < min(w[3], w[4])
    gain = F(0)
    for i in range(1, 5):
        base = gain-(r-1)*w[i]
        assert base+1+y[i] > d
        if i > 1:
            t = (w[i]-(r*w[1] if i < 4 else 0))/(r*(2 if i == 2 else 3)-3)
            assert t > 0
            normal = base+4-2*r+w[i]-(r-1)*y[i]
            late = normal+w[i]+y[i]+t-1
            assert min(normal, late) > F(15, 10**6)
        old, gain = gain, base+y[i]
    drift = gain-old
    assert drift > F(38, 10**7)
    assert old+300000*drift > d
    assert 52000*F(15, 10**6) > d
    assert 6-3*r > F(1, 10)
    p = 2-2/r
    for i in [2, 3]:
        online = 2*i+(i-2)
        assert online-r*(i+(i-2)+p)+p*d*i > F(1, 10)
        weights = [1]+[i*a for a in w[1:]]
        assert max(weights)/min(weights) < F(646, 100)
    print("OK: r =", r, "drift =", drift, "spread < 6.46")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
