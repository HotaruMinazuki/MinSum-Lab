"""Test equation (C) and each max-weight position with exact rational inputs."""

from collections import Counter
from fractions import Fraction as Q
from random import Random


def audit():
    rng = Random(727028)
    stats = Counter()
    for c in (Q(8, 3), Q(11, 4), Q(4), Q(7), Q(10), Q(19)):
        # Positive lower approximation of exp(c) gives conservative rho bounds.
        term = exponential = Q(1)
        for k in range(1, 45):
            term *= c / k
            exponential += term
        rho = 1 / exponential
        assert c * rho < Q(1, 5) and c**2 * rho < Q(1, 2)
        tau = c * rho / (1 - rho)
        assert tau < Q(1, 4)
        for p in ("before", "at", "after"):
            for _ in range(250):
                u = tau * Q(rng.randrange(2, 17), 16)
                tiny = tau * u
                z = Q(rng.randrange(1, 16), 16)
                W = z * tiny + (u if p == "after" else 0)
                V = (1 - z) * tiny + (0 if p == "after" else u)
                assert V + W - u <= rho / (1 + W)
                big = Q(0)
                E = X = Y = Q(0)
                n = 4
                B = 1 + (u if p == "at" else 0)
                K = B
                coeff = Q(0)
                for _ in range(n):
                    h = max(1, (1 // V) * rng.randrange(1, 18) // 16)
                    demand = min(1, h * V) * Q(rng.randrange(6, 17), 16)
                    E += (h - 1) * W / n
                    A = (B + W) / (K * (K + W / n))
                    X += W / n * max(0, (c * demand + X) / K - c * rho)
                    Y += c * W / n * A * max(0, demand - rho * K - rho * (h - 1) / A)
                    coeff += A * W / n
                    K += W / n
                    if p == "before":
                        big = max(big, demand - h * (V - u))
                assert coeff == W / B and K == B + W
                assert X - c * rho * E <= Y
                if p == "before":
                    assert Y <= c**2 * rho * u * big
                elif p == "at":
                    assert Y <= Q(3, 8) * c**2 * u**2
                else:
                    assert not Y
                stats[p] += 1
                stats[p + "_positive"] += X > c * rho * E
    assert stats["before_positive"] and stats["at_positive"]
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(audit())
