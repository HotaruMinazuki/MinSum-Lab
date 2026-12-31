"""Exercise high/low rounding, repeated price drops and physical LSM images."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor
from check_paired import as_batches, score, cover_dp
from check_relay import check_ratio, repeat_transfer
from measured_relay import MeasuredRelay, MeasuredRelayLSM
from sim import KV, frames, verify_kv_reads


def round_sample(x, i, den, t, parity):
    v = x*den
    return floor(v+1) if (t+i+parity)%2 else ceil(v-1)


def audit():
    count = Counter()

    def check(rows, parity=0, exact=True):
        a, path = MeasuredRelay(), []
        error = Q()
        for t, row in enumerate(rows):
            path.append(a.next_quotes(len(row),
                        lambda i, d: round_sample(row[i], i, d, t, parity)))
            p = a.policy
            assert all(0 < u and u >= x for u, x in zip(p.weights, row))
            error += sum(p.weights)-sum(row)
            assert 0 <= error < Q(1, 4)
            if row:
                assert p.cost+1 <= 3*(p.B0+p.S)+p.loss
                assert p.G == 0
            count['frames'] += 1
        xs = as_batches(rows, False)
        cost = score(xs, path).cost
        assert cost <= a.policy.cost
        if exact:
            opt = cover_dp(xs).cost
            assert a.policy.B0+a.policy.S <= opt+error
            check_ratio(cost, opt)
            count['exact_prices_dp'] += 1
        count['traces'] += 1
        count['queries'] += a.quotes

    check([(), (0,), (0, 0)])
    check([(), (), ()])
    for u, v, parity in product((Q(1, 3), Q(17, 7), 9),
                                (Q(3, 5), Q(13, 3), 8), (0, 1)):
        check([(u,), (u, v), (Q(u)/2, v, Q(5, 7)), (Q(u)/3, Q(v)/2, Q(2, 7))], parity)
    # Keep the last very small price positive to avoid tiny solo timers.
    check([tuple(max(Q(1, 3), n) for n in row) for row in repeat_transfer()], exact=False)
    for first, second, last in product((None, KV("x", 2, expires=2, tombstone=1)),
                                      (KV("x", 4), KV("y", 3)),
                                      (None, KV.delete("x", 1), KV("y", 2))):
        xs = (first, second, last, None)
        b, out = MeasuredRelayLSM(), []
        for t, f in enumerate(frames(xs)):
            out.append(b.next_frame(f, lambda i, d: round_sample(f.sizes[i], i, d, t, 0)))
        result = score(xs, out)
        assert result.cost <= b.virtual.policy.cost
        check_ratio(result.cost, cover_dp(xs).cost)
        count['kv_reads'] += verify_kv_reads(xs, out)
        count['lsm_dp'] += 1
    return dict(count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(audit())
