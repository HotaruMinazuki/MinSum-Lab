"""Rational lower-bound certificate for LSM and declining-weight Min-Sum.

Run python -B -m scheduling.overwrite_check. No optimizer is required.
"""
from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path


def batches(w, y):
    """Original prices indexed by key. A key can have one zero-price update."""
    n = len(w)-1
    assert n in (4, 10, 14) and y[1:4] == [0, w[1], w[1]+w[2]]
    current = {}
    rows = []
    fees = {0: Q(1)}
    for i in range(1, n+1):
        erased = set()
        if 4 <= i < n:
            # Only the designated part of the immediately preceding batch stays.
            erased = set(current)-{2*(i-1)}
        elif i == n:
            # Keep all but the unselected part of batch n-1.
            erased = set(current) & {2*(i-1)+1}
        for key in erased:
            del current[key]
        assert sum(current.values()) == y[i]
        keep = w[i]
        if 3 <= i < n-1:
            keep = y[i+1]
        elif i == n-1:
            keep = y[n]-y[n-1]
        assert 0 <= keep <= w[i]
        parts = {2*i: keep, 2*i+1: w[i]-keep}
        issued = {k: v for k, v in parts.items() if v}
        current.update(issued)
        fees.update(issued)
        rows.append((set(issued), erased, set(current)))
    assert len(rows[0][0]) == 1
    return fees, rows


def witness(fees, rows, w, y, end, mode, join, counts):
    """Build the offline path literally, including all obsolete versions.

    Key k has original version k, and its overwrite is denoted by -k.
    File-local LSM and additive global-head prices are checked separately.
    """
    assert not join or end > 2
    universe, dead = {0}, set()
    files = {frozenset({0})}
    read = {}
    total = Q(0)
    for j, (birth, erased, live) in enumerate(rows[:end], 1):
        old = files
        assert not dead & erased
        dead |= erased
        universe |= birth | {-k for k in erased}
        assert universe == {0} | live | dead | {-k for k in dead}
        if j == end and mode == "full":
            files = {frozenset(universe)}
        elif (j == 2 and join) or (j == end and mode == "split"):
            files = {frozenset({0}), frozenset(universe-{0})}
        else:
            fresh = birth | dead | {-k for k in dead}
            files = {f for f in old if f & ((live-birth) | {0})}
            files.add(frozenset(fresh))
        assert set().union(*files) == universe
        for f in files-old:
            lsm = sum(fees[k] for k in f if k == 0 or (k > 0 and -k not in f))
            global_price = sum(fees[k] for k in f if k >= 0 and k not in dead)
            assert lsm == global_price
            total += lsm
        read[j] = len(files)
        if j < end and j >= 4:
            assert read[j] <= 3
    cost = sum(w[:end+1])+(w[1] if join else 0)
    if mode != "stop":
        cost += y[end]+int(mode == "full")
        assert read[end] == (1 if mode == "full" else 2)
    assert total == cost
    counts["literal_offline_paths"] += 1
    return read


def audit():
    data = json.loads(Path(__file__).with_name("overwrite_rows.json").read_text(encoding="utf8"))
    r = Q(*data["ratio"])
    assert r == Q("1.7898")
    denom = data["denominator"]
    assert denom == 10**7
    initial = [Q(0)]+[Q(z, 10000) for z in data["initial_10000"]]
    assert initial[1] == 1 and all(v > u for u, v in zip(initial, initial[1:]))
    d = Q(0)
    counts = Counter()
    residuals = []
    scale = initial[-1]
    smallest = min(b-a for a, b in zip(initial, initial[1:]))
    N = len(initial)-1
    for row in data["rounds"]:
        goal, *values = (Q(v, denom) for v in row)
        n = (len(row)+2)//2
        w = [Q(0), *values[:n]]
        y = [Q(0), Q(0), w[1], w[1]+w[2], *values[n:]]
        assert len(w) == len(y) == n+1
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
            for h, e in [(3, Q(0)), (2, Q(1)), (2, y[i] if i == n else M[i]+times[i])]:
                p = 2-Q(h)/r
                assert 0 <= p <= 1 and r*(2-p) == h
                online = Z+C+1+M[i]+e
                split = Z+y[i]
                full = split+1
                residuals.append(online-r*((1-p)*split+p*full)+p*d*(1+M[i])-goal)
        counts["rounds_of_"+str(n)] += 1
        d = goal
    assert min(residuals) > 0
    p = 2-2/r
    z = initial
    margins = [sum(z)-r*z[-1]]
    for i in range(2, len(z)):
        online = 2*z[i]+sum(z[:i-1])
        offline = z[i]+(1-p)*z[i-2]+p*z[i-1]
        margins.append(online-r*offline+p*d*z[i])
    assert min(margins) > Q(9, 1000)
    power = 0
    while (1 << power)*smallest < scale:
        power += 1
    return {"ratio": str(r), "counts": dict(counts), "comparisons": len(residuals),
            "minimum_row_slack": str(min(residuals)), "continuation": str(d),
            "minimum_start_slack": str(min(margins)), "max_insertions": N,
            "batch_spread_exponent": power}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(json.dumps(audit(), indent=2))
