"""Finite inequalities and exact point capacities for equal positive batches."""
from fractions import Fraction as F
from itertools import product
from .check_reset import params, exp_above
from .hard_random import Layer, exp_below
from .three_slots import Refined, ThreeSlots


def parameters():
    lv = params(4)
    c, b = lv[3].cost, lv[4].beta
    assert F("1.99") < c < F("1.992")
    return lv[:4]+(Layer(c*(1+b), c-1+c*b, b, c*b),)


def four_equal(rng=None):
    return ThreeSlots(rng, _k=4, _lv=parameters())


def audit():
    c = F("1.99")
    assert exp_above(F(".688")) < c
    assert exp_above(F("1.992")) < F("7.34")
    assert c/F("7.34") > F(".27")
    assert c*c*24/(2*37) > F("1.116")
    count, smallest, where = 0, F(1000), None
    for a in range(1, 24):
        f = [F(1)]+[F(100)]*a
        for n in range(14):
            m = a+n
            if n:
                f = [x+c/(m-1) for x in f]
            if m >= 2:
                for b in range(1, a+1):
                    f[b] = min(f[b], f[b-1]/(1-c/m))
                value = f[a]+c*(max(n-3, 0)+max(n-9, 0))/m
                if value < smallest:
                    smallest, where = value, (a, n)
                assert value > F("7.49")
                count += 1
    assert count == 321 and where == (23, 9)
    lv = parameters()
    assert lv[4].bound == lv[4].cost < F("2.306153")
    cases = 0
    for tail in product((0, 1), repeat=9):
        policy = Refined(4, lv)
        caps = [F(0)]*10

        def record(i, t, g, y, delta, k):
            alpha = k*delta/(policy.c*(policy.beta+y+delta))
            assert g.denominator == 1 and 0 <= alpha <= g
            for s in range(i, t+1):
                caps[s] += alpha

        for w in (1, *tail):
            policy.feed(w, record)
        assert all(x <= k for x, k in zip(caps, policy.table.mass))
        cases += 1
    print(count, where, str(smallest), cases, str(lv[4].bound))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    audit()
