"""Exercise the bridge, refund and joint transfer from one synthetic state.

The initial state satisfies the triangle at the entrance to choose().  It is
not generated from an empty input stream. This test isolates branch logic,
including a price change, and makes no claim that the state is reachable.
"""

from fractions import Fraction as Q
from couple import BETA, KAPPA, LAMBDA, RMAX, SLOPE, Couple, File, Unit, Wallet


def transitions():
    a = Couple()
    p = Q(1150)
    v = Q(1576)
    W = Q(554, 1000) * p
    t = Q(35474, 100000) * p
    u = Q(4874, 100000) * p
    start = Q(800)
    e = start + v
    X = Q(536, 1000) * p
    a.now = start
    anchor = File(1, (Unit(0, start, e),), e)
    main = File(2, (Unit(1, e, e + p),), e + p)
    expired = Wallet(4, (Unit(2, start - X, start),), start, Q(0))
    wait = Q(19)
    target = p + v - KAPPA * wait - BETA * p - t - X
    sizes = [(target - wait) / 79] * 79 + [wait]
    assert 0 < sizes[0] < wait
    a.weights = [v, p, X] + sizes
    rest = [expired]
    for j, size in enumerate(sizes, 3):
        rest.append(Wallet(1 << j, (Unit(j, start, start + size),), start + size, BETA * size))
    extra = Q(38, 10)
    for i in range(900):
        k = len(a.weights)
        a.weights.extend([wait, extra])
        cut = start + wait
        rest.append(
            Wallet(
                3 << k,
                (Unit(k, start, cut), Unit(k + 1, cut, cut + extra)),
                cut + extra,
                BETA * (wait + extra),
            )
        )
    assert u <= SLOPE * (RMAX * p - LAMBDA * v)
    assert t - u == LAMBDA * v - Q(127, 100) * p
    a.choose(anchor, rest, main, p, t, u, Q(0))
    phase = a.pools.pop()
    assert phase.is_short and phase.wake == start + wait
    a.now = phase.wake - 1
    # The old group loses mass. Full loss of the first record in each
    # outside file leaves a fresh segment at the next appointment.
    for j in range(3, 83):
        a.weights[j] = (W - X) * sizes[j - 3] / target
    for k in range(83, len(a.weights), 2):
        a.weights[k] = Q(0)
    phase.rest = [a.resize(x) for x in phase.rest]
    a.now = phase.wake
    a.settle(phase)
    phase = a.pools.pop()
    a.now = phase.wake
    a.settle(phase)
    assert [row[0] for row in a.records] == ["delay", "refund", "pair", "paired"]
    assert a.records[1][-1] == Q(3221521, 50000)
    assert a.records[-1][1] == Q(4114, 5) and a.records[-1][-1] == 0
    assert a.booked == a.pools[0].c
    return a.records


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for event in transitions():
        print(*event)
