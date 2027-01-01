"""Replay complete and interval inputs, including nonmonotone measurement errors."""

from collections import Counter
from math import ceil, floor
from random import Random
import argparse
import json
import sys
from pathlib import Path

from decline.general.check_prefix import histories
from decline.general.check_boundary import compare
from sim.general import envelope
from sim.model import union, members
from sim.oracle12_audit import check_rows, deals
from sim.setopt import evaluate, set_dp

thin = __name__ == "__main__" and "--thin" in sys.argv
salvage = thin or __name__ == "__main__" and "--salvage" in sys.argv
restore = salvage or __name__ == "__main__" and "--restore" in sys.argv
marked = restore or (__name__ == "__main__" and "--marks" in sys.argv)
if thin:
    from . import thin as model

    exact, measured = model.ThinIntervals, model.ThinMeasured
elif salvage:
    from . import salvage as model

    exact, measured = model.SalvageIntervals, model.SalvageMeasured
elif restore:
    from . import restore as model

    exact, measured = model.RestoreIntervals, model.RestoreMeasured
elif marked:
    from . import marks as model

    exact, measured = model.MarkIntervals, model.MarkMeasured
else:
    from . import carry as model

    exact, measured = model.CarryIntervals, model.CarryMeasured


def replay(rows, paths, counts, events, *, full=False, noisy=None, eps=model.EPS):
    machine = exact if noisy is None else measured
    a = machine(audit=True, eps=eps)
    virtual, proxy, out, images, pieces, offsets = [], [], [], {}, [], [0]
    for t, row in enumerate(rows):
        if full:
            _, prices, witness = envelope(row, rows[t - 1] if t else ())
        else:
            prices = row
        proxy.append(
            prices if noisy is None else (0,) + tuple(x + model.FLOOR for x in prices[1:])
        )
        n = len(row).bit_length() - 1
        fresh = n > offsets[-1]
        if fresh:
            pieces.append((1 << n) - (1 << offsets[-1]))
            offsets.append(n)

        def quote(i, j):
            assert fresh and 0 <= i < j < len(offsets)
            v = prices[(1 << offsets[j]) - (1 << offsets[i])]
            if noisy is None:
                return v
            y = v * (1 << 17)
            return ceil(y - 1) if (noisy + t + i) % 2 else floor(y + 1)

        files = a.advance(fresh, quote)
        online = {union(pieces[x.bit_length() - 1] for x in members(f)) for f in files}
        virtual.append(tuple(sorted(online)))
        if full:
            images = {x: images.get(x, witness[x]) for x in online}
            out.append(tuple(sorted(set(images.values()))))
        else:
            out.append(virtual[-1])
        if fresh:
            for i in range(len(pieces) - 1):
                end = len(pieces) - 1
                suffix = (1 << end) - (1 << i)
                q = max(model.FLOOR, proxy[t][(1 << offsets[end]) - (1 << offsets[i])])
                fee = sum(w for b, w in a.snapshots[t].items() if not b & ~suffix)
                assert fee <= max(a.budgets[t], model.KAPPA * (1 + eps) * q)
                counts["suffixes"] += 1
        counts["frames"] += 1
    actual = evaluate(rows, out)
    assert actual.cost <= a.cost_upper and actual.build <= a.paid
    if full:
        assert actual.cost <= evaluate(proxy, virtual).cost <= a.cost_upper
    paths = list(paths)
    if len(rows[-1]) <= 8:
        paths.append(set_dp(rows).covers)
        counts["arbitrary_cover_dp"] += 1
    cb, cr = model.coefficients(eps)
    for path in paths:
        view = a.with_transfers() if marked else a
        compare(view, proxy, path, actual, counts, pieces, model=model)
        raw, via = evaluate(rows, path), evaluate(proxy, path)
        assert actual.cost <= cb * raw.build + cr * raw.read
        if noisy is not None:
            assert (
                actual.cost
                <= cb * via.build + model.L * via.read
                <= cb * raw.build + cr * raw.read
            )
    counts["inputs"] += 1
    counts["queries"] += a.queries
    events.update(a.stats)
    return a


def audit_release():
    # A physical file appears when a purely logical package is released.
    a = exact()
    got = []
    for t, row in enumerate(([6], [6, 5], [1, 1, 2], [1, 1, 2])):
        files = a.advance(t < 3, lambda i, j: model.RATE * sum(row[i:j]))
        got.append((files, a.logical_count()))
    assert got == [((1,), 1), ((1, 2), 2), ((1, 2, 4), 4), ((1, 2, 3, 4), 4)]


def partial_cut():
    # The second cancellation inherits the first packet's A-prefix and
    # part of B. The comparison stack rewrites only B and younger records.
    from fractions import Fraction as Q
    from .audit import rewrite

    weights = [
        [7],
        [7, 24],
        [7, 4, Q("1.5")],
        [7, 4, Q("1.5"), Q("1.75")],
        [7, Q("2.5"), 0, 0, 1],
    ]
    weights.extend([weights[-1]] * 15)
    rows = [
        tuple(
            model.RATE * sum(v[i] for i in range(len(v)) if mask & (1 << i))
            for mask in range(1 << len(v))
        )
        for v in weights
    ]
    check_rows(rows)
    path = [(1,), (1, 2), (1, 2, 4), (1, 14)] + [(1, 14, 16)] * 16
    stack = rewrite(path, rows, rows, Counter())[0]
    assert [x[0] for x in stack[:5]] == [1, 2, 4, 14, 16]
    counts, events = Counter(), Counter()
    policy = replay(rows, [path], counts, events)
    assert events["passed"] and events["packet_cut"]
    assert [x[0] for x in policy.transfers] == [1, 2]
    _, issued, released, start, end = policy.transfers[1]
    assert issued == 1 < 3 < released and 0 < end - start < 1
    assert model.RATE * (end - start) <= policy.snapshots[3][2]
    return [dict(counts), dict(events)]


def restore_case():
    from fractions import Fraction as Q

    weights = [
        [7],
        [7, 24],
        [7, Q("0.5"), Q("1.5")],
        [2, Q("0.5"), Q("1.5"), Q("1.75")],
        [1, Q("0.25"), 0, 0, 1],
    ]
    weights.extend([weights[-1]] * 15)
    rows = [
        tuple(
            model.RATE * sum(v[i] for i in range(len(v)) if mask & (1 << i))
            for mask in range(1 << len(v))
        )
        for v in weights
    ]
    check_rows(rows)
    path = [(1,), (1, 2), (1, 2, 4), (1, 14)] + [(1, 14, 16)] * 16
    counts, events = Counter(), Counter()
    policy = replay(rows, [path], counts, events)
    assert policy.restored == 7 * model.RATE
    assert events["repeat"] == events["interior_cut"] == events["restored_blocks"] == 1
    assert events["limited"] == 1
    scale = model.WEIGHT if thin else 1
    assert policy.snapshots[2] == {
        1: scale * 7 * model.RATE,
        2: scale * model.TAG * model.RATE / 2,
    }
    if salvage:
        assert policy.transfers == [(4, 2, 2, 2, 3), (8, 3, 3, 3, 4), (1, 0, 14, 1, Q(9, 4))]
        assert policy.earned == 2 * model.RATE and policy.returned == Q(5, 4) * model.M
    else:
        assert policy.transfers == [(1, 0, 13, Q(1), Q(9, 4))]
    return [dict(counts), dict(events)]


def restored_payment():
    from fractions import Fraction as Q

    weights = [
        [7],
        [7, 24],
        [7, Q("0.5"), Q("1.5")],
    ]
    weights.extend([weights[-1]] * 15)
    rows = [
        tuple(
            model.RATE * sum(v[i] for i in range(len(v)) if mask & (1 << i))
            for mask in range(1 << len(v))
        )
        for v in weights
    ]
    check_rows(rows)
    path = [(1,), (1, 2)] + [(7,)] * 16
    counts, events = Counter(), Counter()
    policy = replay(rows, [path], counts, events)
    assert policy.restored == 7 * model.RATE and policy.shrink == 1
    assert [x for x in policy.receipts if policy.owes(x)] == [(1, 0, 14, 1, 7)]
    view = policy.with_transfers()
    assert (1, 0, 14, 1, 6) in view.receipts
    assert model.RATE * 5 <= policy.snapshots[2][1] < model.RATE * 6
    assert events["discounted_receipt"] == 1 and counts["through_write"] > 0
    return [dict(counts), dict(events)]


def retirement_case():
    counts, events = Counter(), Counter()
    weights = [[12], [12, 10], [0, 10, 2]]
    rows = [
        tuple(
            model.RATE * sum(v[i] for i in range(len(v)) if mask & (1 << i))
            for mask in range(1 << len(v))
        )
        for v in weights
    ]
    check_rows(rows)
    policy = replay(rows, [[(1,), (1, 2), (1, 2, 4)]], counts, events)
    assert events["used_refund"] == 1
    assert policy.transfers == [(2, 1, 1, 1, 2)]
    assert policy.earned == model.RATE and policy.returned == 9 * model.M
    return [dict(counts), dict(events)]


def audit():
    audit_release()
    result = {}
    counts, events = Counter(), Counter()
    for rows, paths in histories():
        replay(rows, paths, counts, events, full=True)
    result["full"] = [dict(counts), dict(events)]
    for name, noisy, seed in [("exact", False, 982712), ("measured", True, 986655)]:
        counts, events = Counter(), Counter()
        rng = Random(seed)
        for i in range(360):
            rows = deals(rng, rng.randrange(1, 8), rng.randrange(2, 15), i % 3)
            check_rows(rows)
            full = [(len(r) - 1,) if len(r) > 1 else () for r in rows]
            overlaps = [
                tuple(sorted({len(r) - 1, rng.randrange(1, len(r))})) if len(r) > 1 else ()
                for r in rows
            ]
            replay(rows, [full, overlaps], counts, events, noisy=i if noisy else None)
        result[name] = [dict(counts), dict(events)]
    # Two nested cancellations: first keep only the local physical
    # coverage, then swallow that pending packet and a younger pool.
    counts, events = Counter(), Counter()
    for first in (9000, 100000):
        rows = [(0, first), (0, first, 10000, first + 10000)]
        rows.append(tuple(first * (m & 1) + 4000 * bool(m & 2) + bool(m & 4) for m in range(8)))
        rows.append(tuple(min(100, rows[-1][m & 7]) + bool(m & 8) for m in range(16)))
        rows.append(tuple(rows[-1][m & 15] + 1000000 * bool(m & 16) for m in range(32)))
        check_rows(rows)
        replay(rows, [[(len(row) - 1,) for row in rows]], counts, events)
    assert events["subsumed"] and events["replace"] and events["retired_pools"]
    result["nested"] = [dict(counts), dict(events)]
    if thin:
        result["restored_payment"] = restored_payment()
    if salvage:
        result["retirement"] = retirement_case()
    if restore:
        result["interior"] = restore_case()
    elif marked:
        result["partial"] = partial_cut()
    result["coefficients"] = list(map(str, model.coefficients(model.EPS)))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    parser.add_argument("--marks", action="store_true")
    parser.add_argument("--restore", action="store_true")
    parser.add_argument("--salvage", action="store_true")
    parser.add_argument("--thin", action="store_true")
    path = Path(__file__).with_name(
        "thin.json"
        if thin
        else "salvage.json"
        if salvage
        else "restore.json"
        if restore
        else "marks.json"
        if marked
        else "carry.json"
    )
    result = audit()
    if parser.parse_args().save:
        path.write_text(
            json.dumps(result, sort_keys=True, indent=2) + "\n", encoding="utf8", newline="\n"
        )
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
