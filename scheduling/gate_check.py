"""Exact arithmetic for the reaction-gated LSM game. Requires SymPy."""

import sympy as S

x, a, b, w, y, v = S.symbols("x a b w y v")
L = S.Rational(792511658875336, 10**15)
U = L + S.Rational(1, 10**15)
R = 54 * x**7 + 285 * x**6 + 299 * x**5 - 110 * x**4 - 132 * x**3 - 64 * x**2 - 27 * x - 4


def sign_poly(f):
    f = S.rem(f, R, x)
    if f == 0:
        return 0
    lo, hi = 0, 0
    for c in S.Poly(f, x).all_coeffs():
        lo, hi = c + min(lo * L, lo * U), c + max(hi * L, hi * U)
    if lo > 0:
        return 1
    assert hi < 0, (f, lo, hi)
    return -1


def sign(f):
    n, d = S.fraction(S.cancel(f))
    q = sign_poly(d)
    assert q
    return q * sign_poly(n)


assert R.subs(x, L) < 0 < R.subs(x, U)
assert sign_poly(R.diff(x)) == 1  # no degree reduction on derivative
r, q, P, D, c = 1 + x, 2 * x - 1, 2 * (1 - x), x * x + x - 1, 1 / (3 * x)
u = 1 / (r + c)
d = x * u
V = D * u - P


def step(g, w, y):
    H = g + P + (1 - x) * w - x * y
    return H, 1 - w - y - H, g + y - x * w


H2, T2, G = step(-x * a, b, a)
H, T, F = step(G, w, y)
W = F - V
R2 = [G - V + b - q * T2 - r * z for z in [a, T2]]
R3 = [W + w - q * T - r * z for z in [y, T + v, 2 * T]]
rows = [
    [0, 2, 3, 5, 7],
    [0, 1, 2, 3, 4, 5],
    [0, 1, 2, 3, 5],
    [0, 2, 3, 5, 11],
    [0, 1, 2, 3, 4, 5],
    [0, 1, 2, 3, 5],
]
for k, support in enumerate(rows):
    forms = [R2[k // 3], H, W, R3[k % 3], v - y + b, a + b - y, v, a, b, w, y, 1 - w - y]
    fs = [forms[i] for i in support]
    vs = [a, b, w, y, v] if 4 in support else [a, b, w, y]
    mat, rhs = S.linear_eq_to_matrix(fs, vs)
    coeff = [1] + [S.cancel(t) for t in mat[1:, :].T.inv() * (-mat[0, :].T)]
    assert all(sign(t) == 1 for t in coeff)
    f = S.cancel(sum(p * t for p, t in zip(fs, coeff)))
    assert not f.has(*vs)
    assert sign(f) == (0 if k == 1 else -1)
    print("dual", k + 1, "support", support, "constant sign", sign(f))

assert sign(D) == 1 and sign(V) == -1
assert sign(x * (2 - x * x + c) - D * (1 - x + c)) == 1
assert sign(q - (1 - x)) == 1
assert sign(P - 2 * x / 8 - S.Rational(1, 10)) == 1
assert sign(q - (2 - x) * S.Rational(3, 8)) == 1
sol = S.solve([R2[0], H, W, a + b - y], [a, b, w, y], dict=True)[0]
A, B, C = [S.cancel(sol[z]) for z in (a, b, w)]
T2a = S.cancel(T2.subs(sol))
T3a = S.cancel(T.subs(sol))
for t in [
    T3a - c * (C - r * A),
    V - (G + b - q * T2 - r * a).subs(sol),
    H.subs(sol),
    F.subs(sol) - V,
    *[p - j for p, j in zip(step(V, u, d), [0, c * u, V])],
]:
    assert sign(t) == 0
for t in [
    A,
    S.Rational(1, 8) - A,
    B - A,
    S.Rational(3, 8) - B,
    d - A,
    A + B - d,
    C - d,
    u - d,
    1 - A - B - C,
    1 - u - d,
    T2a,
    T3a,
    H2.subs(sol),
    1 - x * A,
    1 - x * (A + B),
    (1 + G - x * w).subs(sol),
    1 + V - x * u,
]:
    assert sign(t) == 1
print("root bracket", 1 + L, 1 + U)
for key, z in zip("abcud", [A, B, C, u, d]):
    print(key, S.N(z.subs(x, L), 12))
