"""Optional exact real counterexample audits for FIVE_FRAMES.md."""

import z3 as z


def solve():
    W, x = z.Reals("W x")
    b, d, e, f = z.Reals("b d e f")
    P, Q, R, S = z.Reals("P Q R S")
    u, v, w, g = z.Reals("u v w g")
    ins, J, H = z.Reals("ins J H")
    r = 1 + x
    done = []

    def check(name, assumptions, bad):
        s = z.SolverFor("QF_NRA")
        s.set(timeout=20000)
        s.add(*assumptions, bad)
        res = s.check()
        if res != z.unsat:
            raise ArithmeticError(
                name, str(res), str(s.model()) if res == z.sat else s.reason_unknown()
            )
        done.append(name)

    def req(k, t=W, y=x):
        return z.Or(
            2 * k * y >= t - 1,
            y * y * (t + k + 1) + y * (t + 3) >= t + k - 1,
            y * y * (t + k + 1) + k * y >= t - 1,
        )

    m = [W > 1, W**3 + 7 * W**2 - 29 * W - 51 >= 0, W**3 + 11 * W**2 - 70 * W - 185 <= 0]
    for k in range(1, 5):
        check(f"upper bracket {k}", m, z.Not(req(k, W, z.Q(551, 1000))))
    base = m + [x >= 0, x <= z.Q(551, 1000)] + [req(j) for j in range(1, 5)]
    check("lower bracket", base, x < z.Q(479, 1000))
    check("five frames", base, 9 * x < W - 1)
    check("high bracket", base + [W > 1 + 8 * x], x < z.Q(536, 1000))
    check("high or short", base + [x < z.Q(547, 1000)], W > 1 + z.Q(83, 10) * x)
    check("extra reading", base, W - 1 > x**2 * (W + 5) + 3 * x)
    for j in range(1, 5):
        check(f"smaller cap {j}", base + [P > 1, P <= W], z.Not(req(j, P)))
    # The remaining systems use just these consequences.
    c = [
        x >= z.Q(479, 1000),
        x <= z.Q(551, 1000),
        W <= 1 + 9 * x,
        z.Implies(W > 1 + 8 * x, x >= z.Q(536, 1000)),
        z.Implies(x < z.Q(547, 1000), W <= 1 + z.Q(83, 10) * x),
        W - 1 <= x * x * (W + 5) + 3 * x,
    ]
    cheap = c + [b >= 0, P <= W, P > 1 + 2 * x + r * b, b + 1 <= x * (P + 2)]
    two = cheap + [
        d >= 0,
        Q <= P + d,
        Q <= W,
        Q > 1 + d + x * (b + d + 4),
        d <= u,
        u <= b + d,
        u <= d + 1,
        b + 2 <= x * (P + 3),
        z.Or(z.And(ins == 0, d == 0, u == 0), ins == 1),
    ]
    check("suffix lower two", two, b + u > Q)
    high = W > 1 + 8 * x
    modes = [
        [g == 0],
        [high, ins == 1, u == d + 1, g > 0, g <= z.Q(1, 3), b >= 1 + g],
        [high, ins == 1, u == d + 1, g == 0, b > z.Q(4, 3)],
    ]
    for mode, row in enumerate(modes):
        label = f"mode {mode}: "
        A = two + row
        check(label + "first full then new", A + [ins == 1], b + u + g + 1 > x * (P + d + 4))
        check(label + "second full", A, u + g + 1 > x * (b + Q + 4))
        paid = A + [R <= Q + e, R <= W, e >= 0, R > 1 + e + x * (b + u + e + 6) - g]
        if mode == 0:
            check(label + "can use suffix", paid + [z.Not(high)], b + u >= 2)
        t = paid + [
            e <= v,
            z.Or(
                z.And(J == 0, e == 0, v <= int(mode == 2)),
                z.And(J == 1, v <= e + 1 + (d if mode == 2 else 0)),
            ),
        ]
        check(label + "suffix lower three", t, R < b + u + v)
        check(label + "third full", t, v + 1 + g > x * (b + u + R + 6))
        check(label + "second full in four", t, u + g + v + 2 - J > x * (b + Q + e + 5 + J))
        check(
            label + "first full in four",
            t + [ins == 1],
            b + u + g + v + 2 - J > x * (P + d + e + 5 + J),
        )
        if mode == 0:
            check(label + "quiet second then new", t, e > x * (e + 1))
            three = t
        else:
            check(label + "fourth affordable", t, b + u <= 1)
            if mode == 2:
                check(label + "extra split", t, d >= z.Q(2, 3))
                check(label + "excess", t, x * (b + u - 1) < z.Q(2, 3))
            else:
                check(label + "excess", t, x * (b + u - 1) < g)
    four = three + [
        S <= R + f,
        S <= W,
        f >= 0,
        S > 1 + f + x * (b + u + v + f + 8),
        w >= f,
        z.Or(z.And(H == 0, f == 0, w == 0), z.And(H == 1, w <= 1 + f)),
    ]
    check("four are cheap", four, b + u + v + f >= 1)
    check("suffix lower four", four, S < b + u + v + w)
    check("second full in five", four, u + v + w + 3 - J - H > x * (b + Q + e + f + 6 + J + H))
    check("third full in five", four, v + w + 2 - H > x * (b + u + R + f + 7 + H))
    check("fourth full in five", four, w + 1 > x * (b + u + v + S + 8))
    check("first full surcharge", four, w - H > x * H)
    return done


if __name__ == "__main__":
    items = solve()
    print("infeasible counterexample systems", len(items))
    print(*items, sep="\n")
