"""Independent discrete exercise for the discount proof, using explicit witness minima."""

from fractions import Fraction as F

r = F(4503, 2500)
L = 10**10
a, b, c, d, e = (i * 100000 for i in (4411, 21221, 36502, 36150, 45091))
g = F(0)
oo = 999999 * L
mins = {}


def rec(k, v, i):
    mins[k] = min(mins.get(k, (oo, 0)), (v, i))


for i, (w, y, u) in enumerate(
    [(a, 0, a), (b, a, a + b), (c, a + b, a + b + c - d)] + [(e, d, 0)] * 1000, start=1
):
    q = L - u
    # Charge insertion day reads exactly once for all cases, at use of their row
    B = g + w - r * (w + 4)
    rec("arrival event", B + q, i)
    if i > 1:
        early = a if i <= 3 else 0
        nf = 2 if i == 2 else 3
        t = (w - r * early) / (nf * r - 3)
        # t in querying days, already scaled
        cutoff = t.numerator // t.denominator
        assert 1 <= cutoff < 100 * L - 1
        # Evaluate both discrete ends for timely continuations
        k_low = min(w + 3 * (s - 1) + 2 - r * (early + nf * s) for s in (1, cutoff))
        rec("waiting premium", k_low, i)
        # First early E: online can then use two, after paying q, at earliest s=1.
        # First late combine: earliest s=cutoff+1. No earlier event: K-1 days using three.
        for category, s, build in (
            ("just reset", None, 0),
            ("earlier E", 1, q),
            ("late combine", cutoff + 1, y + w),
        ):
            start = 1 if s is None else s + 1
            # offline breakpoint q is integral
            for K in (start, max(start, q), 100 * L):
                qr = 3 * (K - 1) + 1 if s is None else 3 * (s - 1) + 2 * (K - s) + 1
                witness = min(y + 2 * K, y + q + K)
                rec(category, B + build + q + y + w + qr - r * witness, i)
        rec("timeout", B + 200 * L - r * (y + q + 100 * L), i)
    else:
        k_low = 0
    g = B + y + min(0, k_low)
rec("forced end", g, 1003)
for k, (v, i) in mins.items():
    print(k, i, v, float(v / L))
guarantee = min(v for k, (v, _) in mins.items() if k != "waiting premium")
total = (1 - r) * L + 1 - r + 5000 * guarantee
print("total normalized gap", float(total / L))
assert total > F(19, 100) * L
