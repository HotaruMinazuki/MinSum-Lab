"""Actual LSM traces for the segment charges of gate_lower.md, integer units."""

from collections import Counter
from random import Random

from sim import KV, interval_optimum, verify_kv_reads


def audit():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = Random(129001)
    counts = Counter()

    def split(size):
        if size <= 1 or rng.randrange(4) == 0:
            return [size]
        v = rng.randint(1, size - 1)
        return [v, size - v]

    def subset(vals):
        keep = {}
        for key in vals:
            if rng.randrange(2):
                keep[key] = vals[key]
        if not keep:
            return vals.copy()
        return keep

    for tick in range(1300):
        L = rng.choice((10, 12, 16, 19, 23, 25, 32, 40))
        trace = [KV("X", L)]
        lower = L + 1
        current = {}
        serial = 0
        for n in [5] if tick % 5 else [3, 2]:
            previous = {}
            a = rng.randint(1, L // 8)
            b = rng.randint(a, 3 * L // 8)
            immediate = bool(rng.randrange(2))
            counts["immediate" if immediate else "delayed"] += 1
            for i in range(1, n + 1):
                if i == 1:
                    keep = {}
                    weights = [a]
                elif i == 2:
                    keep = current.copy()
                    weights = split(b)
                else:
                    max_y = L - (1 if i == n else 2)
                    keep = subset(current if i == 3 else previous)
                    if sum(keep.values()) > max_y:
                        keep = previous.copy()
                    weights = split(rng.randint(1, max_y + 1 - sum(keep.values())))
                fresh = {}
                for cost in weights:
                    serial += 1
                    fresh[serial] = cost
                batch = [KV(k, v) for k, v in fresh.items()]
                batch += [KV.delete(k, 0) for k in current if k not in keep]
                current = {**keep, **fresh}
                previous = fresh
                w, y = sum(fresh.values()), sum(keep.values())
                if i == n:
                    s = rng.choice((1, L, rng.randint(1, L)))
                elif i == 1 or (i == 2 and immediate):
                    s = 1
                else:
                    high = L - w - (a if i == 2 else 0)
                    s = rng.choice((1, high, rng.randint(1, high)))
                if i == 1 or (i == 2 and immediate and i < n):
                    p = 0
                elif i == 3 and immediate:
                    extra = max(0, y - b)
                    p = min(y, s + extra, 2 * s)
                    counts["special"] += 1
                    counts["needs_extra"] += int(p > s)
                else:
                    p = min(y, s)
                lower += w + 2 * s + p
                trace += [batch] + [None] * (s - 1)
        opt = interval_optimum(trace)
        assert opt.cost >= lower, (opt.cost, lower, trace)
        counts["tight"] += int(opt.cost == lower)
        counts["traces"] += 1
        counts["frames"] += len(trace)
        counts["reads"] += verify_kv_reads(trace, opt.covers)
    return dict(counts)


if __name__ == "__main__":
    print(audit())
