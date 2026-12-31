"""Recheck the boundary credit against arbitrary comparison paths."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from .audit import rewrite, weighted
from . import boundary as baseline
from .check_prefix import histories
from sim.general import envelope
from sim.model import members, union
from sim.oracle12_audit import check_rows, deals
from sim.setopt import evaluate, set_dp


def compare(a, rows, path, actual, stats, pieces=None, *, model=baseline):
    A, KAPPA, FLOOR = model.A, model.KAPPA, model.FLOOR
    L, RATE, coefficients = model.L, model.RATE, model.coefficients
    sparse = pieces is not None
    eps = a.eps if sparse else 0
    floor = ([(Q(0),)+tuple(max(FLOOR, x) for x in row[1:]) for row in rows]
             if sparse else a.floor_rows)
    env = [envelope(row, check=False)[1] for row in floor] if sparse else a.crows
    nf, b, r, _, reads = rewrite(path, floor, env, stats)
    raw = evaluate(rows, path)
    assert r == raw.read and b <= raw.build+FLOOR*r and a.B0 <= b
    bill, meters = Counter(), defaultdict(list)

    def expand(block):
        return union(pieces[z.bit_length()-1] for z in members(block)) if sparse else block

    for block, first, second, lo, hi in a.receipts:
        duty = expand(block)
        z = duty & -duty
        assert first <= lo < hi <= second+1
        cross = next((i for i in range(first+1, second+1) if nf[i][0] & z), None)
        if cross is None:
            holder, = (h for h in nf[first][1] if h[0] & z)
            assert all(holder in nf[t][1] for t in range(first, second+1))
            meters[holder].append((lo, hi))
            stats["through_read"] += 1
        else:
            assert block in a.snapshots[cross]
            old = nf[cross][0] ^ expand(a.batches[cross])
            assert not duty & ~old
            bill[cross, block] += RATE*(hi-lo)
            fee = a.snapshots[cross][block] if sparse else env[cross][duty]
            assert bill[cross, block] <= fee
            stats["through_write"] += 1

    old = total = 0
    for t, batch in enumerate(a.batches):
        if not batch:
            continue
        x = nf[t][0] ^ expand(batch)
        cost = sum(bill[t, block] for block in a.snapshots[t])
        price = floor[t][x] if sparse else env[t][x]
        limit = a.budgets[t] if sparse else 0
        assert cost <= max(limit, KAPPA*(1+eps)*price)
        total += cost
        old += price
    assert old <= b
    if sparse:
        assert sum(a.budgets) <= eps*b
    occupied = 0
    for windows in meters.values():
        windows.sort()
        assert all(x[1] <= y[0] for x, y in zip(windows, windows[1:]))
        occupied += sum(hi-lo for lo, hi in windows)
    assert occupied <= reads <= r
    assert a.H1 == total/RATE+occupied <= (KAPPA*(1+eps)+eps)*b/RATE+r
    assert actual.cost <= (1+A)*a.B0+(2+A)*a.P+L*a.H1
    bc, rc = coefficients(eps)
    assert actual.cost <= bc*b+L*r <= bc*raw.build+rc*raw.read
    stats["paths"] += 1


def sparse_run(rows, rng, stats, events, eps, *, model=baseline):
    KAPPA, FLOOR, Intervals = model.KAPPA, model.FLOOR, model.Intervals
    a = Intervals(eps=eps, audit=True)
    out, pieces, offsets = [], [], [0]
    for row in rows:
        n = len(row).bit_length()-1
        new = n > offsets[-1]
        if new:
            pieces.append((1 << n)-(1 << offsets[-1]))
            offsets.append(n)

        def ask(i, j):
            assert 0 <= i < j < len(offsets)
            return row[(1 << offsets[j])-(1 << offsets[i])]
        prior = a.queries
        files = a.advance(new, ask)
        if not new:
            assert prior == a.queries
        out.append(tuple(union(pieces[x.bit_length()-1] for x in members(f)) for f in files))
        if new:
            for i in range(len(pieces)-1):
                block = (1 << (len(pieces)-1))-(1 << i)
                fee = sum(w for s, w in a.snapshots[-1].items() if not s & ~block)
                assert fee <= max(a.budgets[-1], KAPPA*(1+eps)*max(FLOOR, ask(i, len(pieces)-1)))
    actual = evaluate(rows, out)
    assert actual.build <= a.paid and actual.cost <= a.cost_upper
    assert actual.read == a.reads
    full = [(len(row)-1,) if len(row)>1 else () for row in rows]
    repeated = []
    for row in rows:
        m = len(row)-1
        if m:
            repeated.append(tuple(sorted({m, rng.randint(1, m)})))
        else:
            repeated.append(())
    for path in (full, repeated):
        compare(a, rows, path, actual, stats, pieces, model=model)
    if len(rows[-1]) <= 8:
        compare(a, rows, set_dp(rows).covers, actual, stats, pieces, model=model)
        stats["arbitrary_cover_dp"] += 1
    events.update(a.stats)
    stats["interval_inputs"] += 1
    stats["interval_frames"] += len(rows)
    stats["interval_queries"] += a.queries


def check_rotations(stats, model=baseline):
    RATE, Boundary, Intervals = model.RATE, model.Boundary, model.Intervals
    seen = Counter()
    for den in (151, 154, 161, 167):
        price = 5*RATE/den
        for gaps in ((0, 1, 0), (0, 0, 0), (1, 0, 1), (2, 1, 1)):
            ws = [price]
            for g in gaps:
                ws += [None]*g+[price]
            for sparse in (True, False):
                cls = Intervals if sparse else Boundary
                literal, fast = cls(jumps=False), cls()
                n = 0
                for row in weighted(ws+[None]):
                    k = len(row).bit_length()-1
                    args = (n != k, lambda a, b: row[(1 << b)-(1 << a)]) if sparse else (row,)
                    n = k
                    assert literal.advance(*args) == fast.advance(*args)
                    for key in ("H0", "H1", "late", "loss", "area", "built", "paid", "P",
                                "reads", "boundary", "boundary_loss", "expired", "retired", "now", "advanced"):
                        assert getattr(literal, key) == getattr(fast, key)
                    # Pool equality intentionally uses identity in the scheduler.
                    assert repr(literal.pools) == repr(fast.pools)
                seen.update(fast.stats)
                stats["rotation_checks"] += 1
    assert seen["cycles_2"] > 0 and seen["cycles_3"] > 0


def audit(model=baseline):
    Boundary, EPS, coefficients = model.Boundary, model.EPS, model.coefficients
    stats, events, sparse_events = Counter(), Counter(), Counter()
    for rows, paths in histories():
        a = Boundary()
        for row in rows:
            a.advance(row)
        actual = evaluate(rows, a.actual)
        assert a.cost == actual.cost
        for path in paths:
            compare(a, rows, path, actual, stats, model=model)
        if len(rows[-1]) <= 8:
            compare(a, rows, set_dp(rows).covers, actual, stats, model=model)
            stats["arbitrary_cover_dp"] += 1
        events.update(a.stats)
        stats["full_inputs"] += 1
        stats["full_frames"] += len(rows)

    rng = Random(982712)
    for i in range(448):
        rows = deals(rng, rng.randrange(1, 8), rng.randrange(2, 15), i % 3)
        check_rows(rows)
        sparse_run(rows, rng, stats, sparse_events, (EPS, Q(0), Q(1, 8), EPS)[i % 4], model=model)

    for ws in product((Q(1, 4), 1, 6, 10), repeat=3):
        both = [Boundary(jumps=flag) for flag in (False, True)]
        for row in weighted([*ws, None, None]):
            assert both[0].advance(row) == both[1].advance(row)
            for k in ("H0", "H1", "loss", "area", "built", "paid", "P", "cost",
                      "boundary", "boundary_loss"):
                assert getattr(both[0], k) == getattr(both[1], k)
        stats["jump_checks"] += 1
    check_rotations(stats, model)
    assert all(events[k] for k in ("boundary_paid", "reserve_needed", "boundary_expired",
                                    "take_sleep", "rescan", "fired_loss"))
    return {"checks": dict(stats), "full": dict(events), "interval": dict(sparse_events),
            "table_coefficients": list(map(str, coefficients(0))),
            "interval_coefficients": list(map(str, coefficients(EPS)))}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    path = Path(__file__).with_name("boundary.json")
    result = audit()
    if parser.parse_args().save:
        path.write_text(json.dumps(result, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
