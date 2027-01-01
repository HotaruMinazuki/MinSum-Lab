"""Optional exact real-arithmetic counterexample search for the three-frame lemma."""

import z3 as z


def solve():
    W, x, b, d, e, P, Q, R, u = z.Reals("W x b d e P Q R u")
    r = 1 + x
    allow = [
        W >= 1,
        W**3 + 7 * W**2 - 29 * W - 51 <= 0,
        x >= 0,
        z.Or(2 * x >= W - 1, x * (x * (W + 2) + W + 3) >= W),
        z.Or(4 * x >= W - 1, x * (x + 1) * (W + 3) >= W + 1, x * (x * (W + 3) + 2) >= W - 1),
    ]
    done = []

    def check(name, conditions, bad):
        s = z.SolverFor("QF_NRA")
        s.set(timeout=30000)
        s.add(*conditions, bad)
        result = s.check()
        if result != z.unsat:
            raise ArithmeticError(
                name, str(result), str(s.model()) if result == z.sat else s.reason_unknown()
            )
        done.append(name)

    check("third day affordable", allow, 6 * x < W - 1)
    first = [*allow, b >= 0, P >= b, P <= W, P + 1 > r * (b + 2)]
    check("first deferral", first, b + 1 > x * (P + 2))
    second = first + [d >= 0, d <= Q, Q <= W, Q <= P + d]
    # If we reset on day 2: separate the cases with and without an insertion.
    check("reset after quiet", second + [d == 0], b + 3 + Q > r * (P + 2))
    check("reset after new", second + [Q + 1 <= d + 2], b + 3 + Q > r * (P + Q + 2))
    check("reset after new with two reads", second, b + 3 + Q > r * (P + d + 3))
    paid = [*second, Q > 1 + d + x * (b + d + 4), u >= d, u <= d + b, u <= 1 + d]
    check("second deferral", paid, b + 2 > x * (P + 3))
    check("old remainder", paid, b + u > Q)
    check("expensive second reset", paid, u + 1 > Q)
    check("new after full", paid, Q + 1 < d + 2)
    last = [*paid, e >= 0, R >= e, R <= Q + e, R <= W]
    A = b + u + R + 5
    check("stop at 2, first full, new", paid, b + u + 4 > r * (P + d + 3))
    check("stop at 2, first full, quiet", paid + [d == 0, u == 0], b + 4 > r * (P + 2))
    check("old full, second quiet", last + [d == 0, u == 0], A > r * (P + 3 + e))
    check("old full, second new", last, A > r * (P + d + 4 + e))
    check("first split, second full", last, A > r * (b + Q + 4 + e))
    check("all split", last, A > r * (b + u + 6))
    # Each failed threshold test supplies a fixed-weight recurrent witness.
    cap = [W >= 1, x >= 0]
    check(
        "witness one",
        cap + [2 * x < W - 1, x * (x * (W + 2) + W + 3) < W],
        (W - 1 - 2 * x) <= (1 + x) * (x * (W + 2) - 1),
    )
    weak = cap + [4 * x < W - 1, x * (x + 1) * (W + 3) < W + 1, x * (x * (W + 3) + 2) < W - 1]
    check("witness two, entry", weak, (W - 1 - 2 * x) <= (1 + x) * (x * (W + 3) - 2))
    check("witness two, delay", weak, W - 1 - 4 * x <= x * (x * (W + 3) - 2))
    return done


if __name__ == "__main__":
    out = solve()
    print("infeasible counterexample systems", len(out))
    print(*out, sep="\n")
