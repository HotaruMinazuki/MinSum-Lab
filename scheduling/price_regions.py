"""Search for uncovered regions of the three-arrival policy by rational linear arithmetic.
Optional dependency: z3-solver. Run as python -B -m scheduling.price_regions.
"""
from z3 import And, If, Not, Or, RealVal, Reals, SolverFor, unsat


def minimum(a, *others):
    for b in others:
        a = If(a <= b, a, b)
    return a


def maximum(*items):
    return -minimum(*(-x for x in items))


def empty(name, *parts):
    solver = SolverFor("QF_LRA")
    solver.add(*parts)
    status = solver.check()
    if status != unsat:
        raise ArithmeticError((name, status, solver.model() if str(status) == 'sat' else None))
    print(name, "empty")


def regions():
    u, v, w, t, s = Reals("u v w t s")
    x = RealVal("0.75326")
    r = 1 + x
    g, G = 1+u, 1+u+v
    P = u+v+2*t
    a, h = minimum(u, 1), minimum(u, 1-t)
    d = g-h
    B = x*P + x*g - v - (1-x)*d
    delta = B-a-v
    area = And(u >= 0, v >= 0, t >= 0, t <= 1, x*u <= 1, x*P <= g)
    box = And(395 <= 1000*u, 1000*u <= 397, 417 <= 1000*v, 1000*v <= 420, 1000*t <= 1)
    pair = And(B >= a, x*P >= a)
    spare = r*minimum(3*delta, h+2*delta) - 3*delta
    now = And(pair, Or(delta <= 0, spare <= v))
    late = And(delta >= 0, x*P + spare >= a+v)
    outside = And(area, Not(box), B < d)
    empty("second arrival", outside, Not(now), Not(late))

    l = minimum(3*s, h+2*s, g+s)
    f = {1: G+l, 2: minimum(g+s, 1-t+2*s+v, 3*s+u+v, 2*s+2*u+v),
         3: minimum(h+2*s, 3*s+v), 4: 3*s}
    D = maximum(*((f[1]-f[j])/(j-1) for j in (2, 3, 4)))
    common = And(area, s >= 0, s <= d, w >= 0)

    def search(name, where, k, C, m, small):
        q = r*(P+l)-C+x*w
        end = q+x*G-w-(1-x)*D
        # r*j > k holds precisely for j >= k-1, k=3 or 4.
        y = maximum(RealVal(0), *((m+w-q-r*(f[j]-l))/(r*j-k)
                                   for j in range(k-1, 5)))
        options = (
            q >= G,
            And(m <= q, m <= end),
            And(small <= q, small+D <= end),
            And(y <= D, m+w+(k-2)*y <= end,
                *(m+w+k*y <= q+r*(f[j]-l+j*y) for j in range(1, k-1))),
        )
        empty(name, common, where, Or(q < 0, Not(Or(*options))))

    # This includes all s in the exceptional box before the second pair is formed.
    search("three earlier files", True, 4, P+3*s, G-maximum(1, u, v), minimum(a, v))
    m = minimum(g-a, a+v)
    search("immediate pair", And(outside, now), 3, P+2*s+a, m, 0)
    search("delayed pair", And(outside, Not(now), late, s >= delta),
           3, P+2*s+a+v+delta, m, 0)


if __name__ == "__main__":
    regions()
