"""Exact one-round bounds for the two-weight randomized LSM lower bound."""

from fractions import Fraction as F
from math import factorial
import json
from pathlib import Path


def exp_minus(t):
    assert isinstance(t, (F, int))
    t = F(t)
    # Taylor remainder has the sign of the next term on [0,+infinity).
    assert 0 <= t <= 1
    lo = sum((-t) ** k / factorial(k) for k in range(16))
    hi = lo + t**16 / factorial(16)
    assert 0 < lo < hi <= 1
    return lo, hi


def bounds():
    w, v, alpha = F(47, 100), F(73, 100), F(28, 100)
    a, p = 1 + w, 1 - w
    P = a + v
    assert P == F(11, 5) and a - w == 1
    assert w + v >= P / 2 and 0 < w < v < 1
    assert 0 < alpha < 1
    assert p * a + w * w == 1
    # At the second break point exp(-gamma)=p/a exactly.
    assert a * (1 + p / a) / 2 == 1
    assert exp_minus(2 / P)[0] > p / a > F(1, 2**32)
    elo, ehi = exp_minus(alpha)
    # E T_1 and E min(1,T_1) in the untruncated law.
    avg_lo = p * (1 + w * elo)
    avg_hi = p * (1 + w * ehi)
    rent_hi = avg_hi - p * a * exp_minus((1 + w * alpha) / a)[0]
    prob_lo, prob_hi = 1 - p * ehi, 1 - p * elo

    def second_hi(t):
        return a * (1 - exp_minus(2 * t / P)[0]) / 2

    online = w + 1 + avg_lo + prob_lo * (v + 2)
    offline = w + avg_hi + rent_hi + prob_hi * (v + 1 + second_hi(w) + second_hi(1))
    assert isinstance(online, F) and isinstance(offline, F)
    assert online > F(38247222, 10**7)
    assert offline < F(29990211, 10**7)
    assert online > F(12753235, 10**7) * offline
    M, N, T = 32768, 10**10, 32
    C = F(127532, 10**5)
    loss = F(8, 2**T) + 10 * C / N
    gap = (1 - C) * (1 + F(1, N)) + M * (online - C * offline - loss)
    assert gap > F(3, 40)
    return dict(
        target=str(C),
        rounds=M,
        weight_scale=N,
        cutoff=T,
        online_lower_trillionths=int(10**12 * online),
        offline_upper_trillionths=1 + int(10**12 * offline),
        ratio_lower_billionths=int(10**9 * online / offline),
        normalized_gap_lower_millionths=int(10**6 * gap),
    )


def cover_checks():
    """Exhaust the projections of arbitrary covers on up to three positive heads."""

    def covers(n):
        total = (1 << n) - 1
        for mask in range(1 << total):
            files = frozenset(x for x in range(1, total + 1) if mask & (1 << (x - 1)))
            union = 0
            for file in files:
                union |= file
            if union == total:
                yield files

    price = [sum(x for i, x in enumerate((100, 47, 73)) if file >> i & 1) for file in range(8)]
    left, right = list(covers(2)), list(covers(3))
    tests = 0
    for before in left:
        for inserted in right:
            extra = sum(price[f] for f in inserted - before) - 73
            has_pair = any(f.bit_count() >= 2 for f in inserted)
            if 7 in inserted:
                assert extra >= 147
                continue
            if 3 not in before and has_pair:
                assert extra >= 47
            for last in right:
                W = sum(price[f] for f in last - inserted)
                for rate in (110, 220):
                    bill = W + rate * (len(last) - 1)
                    assert bill >= rate
                    if 3 not in before and not has_pair:
                        assert bill >= 220
                    tests += 1
    for inserted in left:
        assert sum(price[f] for f in inserted - {1}) - 47 >= (100 if 3 in inserted else 0)
        if 3 in inserted:
            continue
        for last in left:
            W = sum(price[f] for f in last - inserted)
            for rate, bonus in ((100, 47), (147, 0)):
                assert W + rate * (len(last) - 1) + (bonus if 3 not in last else 0) >= 147
                tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    result = bounds()
    result["cover_checks"] = cover_checks()
    assert result == json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))
    print(json.dumps(result, indent=2))
