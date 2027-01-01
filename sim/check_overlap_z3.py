"""Optional real-arithmetic counterexample search for RANDOM_TWO.md."""

import z3 as z


def run():
    w, t, u = z.Reals("w t u")
    k = z.Q(29, 100)
    done = []

    def no(name, eq):
        s = z.SolverFor("QF_NRA")
        s.set(timeout=30000)
        s.add(*eq)
        a = s.check()
        if a != z.unsat:
            raise ArithmeticError(
                name, str(a), str(s.model()) if a == z.sat else s.reason_unknown()
            )
        done.append(name)

    qmin = k * (1 + u / 4)
    no(
        "pair",
        [
            t > 0,
            u >= 0,
            u + t <= 1,
            2 * u * ((1 - k) * t - qmin) > z.Q(19, 100) * t * t * (1 + u),
        ],
    )
    no("triple", [t > 0, u >= 0, u + t <= 1, 2 * u * ((1 - 2 * k) * t - qmin) > z.Q(1, 50) * t])
    s = 7 * w / 8
    no(
        "price",
        [
            w > 0,
            w <= 1,
            s * (1 + w - s) < k * w / 2 * ((2 + w + s) * (1 + w) - s * (1 + w - s)),
        ],
    )
    P, p, b, x, q = z.Reals("P p b x q")
    A = [
        p > 1,
        p <= P,
        P <= 2,
        b == P - p,
        x > 0,
        x <= z.Q(1, 4),
        x * (P + p) * P >= (1 + x) * (p - 1) * (P + 1 - p),
        z.Or(q == 1 - x, q * (p - 1) == x * (b + 2)),
    ]
    no("two frames", A + [1 + b - x * (1 + 2 * P) - (1 + b) * q > 0])
    r = z.Real("r")
    no(
        "probability transfer",
        A + [r >= q, 1 + b - x * (1 + 2 * P) - (1 + b) * r + (1 + b) * (r - q) > 0],
    )
    return done


if __name__ == "__main__":
    print("infeasible counterexample systems", run())
