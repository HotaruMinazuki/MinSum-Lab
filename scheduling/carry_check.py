"""Exact certificate for the two continuing branches in carry_lower.md."""
from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path

from .overwrite_check import batches, witness


def handoff(frames, fees, i, counts):
    """File 0 is the frozen anchor. All other old keys are local to this row."""
    born = set().union(*(frame[0] for frame in frames[:i]))
    dead = set().union(*(frame[1] for frame in frames[:i]))
    live = frames[i-1][2]
    assert born == dead | live and not dead & live
    old = born | {-k for k in dead}
    updates = {-k for k in live}
    assert not old & updates
    carry = old | updates
    assert carry == born | {-k for k in born}
    def cost(file):
        return sum(fees[k] for k in file if k == 0 or (k > 0 and -k not in file))
    assert cost(carry) == 0 and cost({0} | carry) == 1
    assert cost({0} | old) == 1+sum(fees[k] for k in live)
    counts["split_to_next"] += 1


def audit():
    data = json.loads(Path(__file__).with_name("carry_rows.json").read_text(encoding="utf8"))
    r = Q(*data["ratio"])
    assert r == Q("1.79214")
    denom = data["denominator"]
    assert denom == 10**8 and len(data["rounds"]) == 30
    d = Q(0)
    counts = Counter()
    residuals = []
    scale = smallest = Q(1)
    N = 1
    for row in data["rounds"]:
        goal, *values = (Q(v, denom) for v in row)
        n = (len(row)+2)//2
        w = [Q(0), *values[:n]]
        y = [Q(0), Q(0), w[1], w[1]+w[2], *values[n:]]
        assert len(w) == len(y) == n+1 == 15
        assert 0 <= d < goal < 1 and min(w[1:]) > 0
        fees, frames = batches(w, y)
        M = [u+v for u, v in zip(w, y)]
        N += n
        scale *= 1+max(M)
        smallest = min(smallest, min(w[1:]))
        times = {}
        for j in range(2, n):
            price = w[1] if j <= 3 else Q(0)
            reads = 2 if j == 2 else 3
            t = (w[j]-r*price)/(r*reads-3)
            assert t > 0
            times[j] = t
            for s in (Q(0), t):
                assert w[j]+3*s >= r*(price+reads*s)
                counts["delay_endpoints"] += 1
        for i in range(1, n+1):
            for mode in ("stop", "split", "full"):
                for join in ([False, True] if i > 2 else [False]):
                    reads = witness(fees, frames, w, y, i, mode, join, counts)
                    if join:
                        assert reads[2] == 2
                        if i > 3:
                            assert reads[3] == 3
            Z = sum(w[:i+1])
            C = sum(y[:i])
            residuals.append(1+y[i]+C-(r-1)*Z-goal)
            if i == 1:
                continue
            if d:
                handoff(frames, fees, i, counts)
            for h, e in [(3, Q(0)), (2, Q(1)), (2, y[i] if i == n else M[i]+times[i])]:
                p = 2-Q(h)/r
                assert 0 <= p <= 1 and r*(2-p) == h
                online = Z+C+1+M[i]+e
                split = Z+y[i]
                full = split+1
                residuals.append(online-r*((1-p)*split+p*full)+(1-p)*d+p*d*(1+M[i])-goal)
        counts["rounds_of_"+str(n)] += 1
        d = goal
    assert min(residuals) > 0
    margin = 1-r+d
    assert margin > Q(39, 1000)
    power = 0
    while (1 << power)*smallest < scale:
        power += 1
    return {"ratio": str(r), "counts": dict(counts), "comparisons": len(residuals),
            "minimum_row_slack": str(min(residuals)), "continuation": str(d),
            "minimum_start_slack": str(margin), "max_insertions": N,
            "batch_spread_exponent": power}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(json.dumps(audit(), indent=2))
