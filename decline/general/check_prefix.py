"""Replay every charged General service against physical comparison paths."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from .audit import allcovers, random_case, rewrite, weighted
from .prefix import A, BUILD, FLOOR, KAPPA, L, RATE, READ, Prefix
from sim.setopt import evaluate, set_dp


def compare(a, path, stats):
    nf, b, r, _, reads = rewrite(path, a.floor_rows, a.crows, stats)
    raw = evaluate(a.rows, path)
    assert r == raw.read and b <= raw.build+FLOOR*r and a.B0 <= b
    bill, meters = Counter(), defaultdict(list)
    for block, first, second, lo, hi in a.receipts:
        z = block & -block
        assert first <= lo < hi <= second+1
        crossing = next((i for i in range(first+1, second+1) if nf[i][0] & z), None)
        if crossing is not None:
            i = crossing
            assert block in a.snapshots[i]
            assert not block & ~(nf[i][0] & ~a.batches[i])
            bill[i, block] += RATE*(hi-lo)
            assert bill[i, block] <= a.crows[i][block]
            stats["through_write"] += 1
        else:
            holder, = (h for h in nf[first][1] if h[0] & z)
            assert all(holder in nf[t][1] for t in range(first, second+1))
            meters[holder].append((lo, hi))
            stats["through_read"] += 1
    old = total = Q(0)
    for i, batch in enumerate(a.batches):
        if batch:
            x = nf[i][0] & ~batch
            cost = sum(bill[i, block] for block in a.snapshots[i])
            assert cost <= KAPPA*a.crows[i][x]
            total += cost
            old += a.crows[i][x]
    assert old <= b
    occupied = Q(0)
    for windows in meters.values():
        windows.sort()
        assert all(x[1] <= y[0] for x, y in zip(windows, windows[1:]))
        occupied += sum(hi-lo for lo, hi in windows)
    assert occupied <= reads <= r
    assert a.H1 == total/RATE+occupied <= KAPPA*b/RATE+r
    assert a.cost <= (1+A)*a.B0+(2+A)*a.P+L*a.H1
    assert a.cost <= BUILD*b+L*r <= BUILD*raw.build+READ*raw.read
    stats["paths"] += 1


def histories():
    abc = (0, 1, 1, 1, 1, 1, 1, 2)
    for ns in ((1, 2, 3), (1, 2, 2, 3)):
        yield [abc[:1 << i] for i in ns], product(*(allcovers(n) for n in ns))
    # Test empty inputs, zero prices, a late free set and true packet replacement.
    yield [(0,)]*4, [[()]*4]
    yield [(0, 0), (0,)*4, (0,)*8], [[(1,), (1, 2), (3, 4)]]
    yield [(0, 1), (0, 1, 0, 1), (0,)*8], [[(1,), (1, 2), (2, 5)]]
    rows = weighted([60, 50, 40, 30, 20, 1000])
    rows.append(tuple(rows[2][x & 7]+2*bool(x & 56)+bool(x & 64) for x in range(128)))
    rows.append((0,)+(1,)*255)
    yield rows, [[(len(r)-1,) for r in rows]]
    for first, second, third in product((1, 4, 6, 16, 40, 52), repeat=3):
        rows = weighted([first, second, third]+[None]*5)
        yield rows, [[(len(r)-1,) for r in rows]]
    rng = Random(544)
    for i in range(640):
        rows, paths = random_case(rng)
        yield rows, paths
        if i % 8 == 0:
            yield rows[::2], [path[::2] for path in paths]


def run():
    stats, events = Counter(), Counter()
    for rows, paths in histories():
        a = Prefix()
        for row in rows:
            a.advance(row)
        assert a.cost == evaluate(rows, a.actual).cost
        for path in paths:
            compare(a, path, stats)
        if len(rows[-1]) <= 8:
            opt = set_dp(rows)
            compare(a, opt.covers, stats)
            assert opt.cost <= a.cost <= READ*opt.cost
            stats["arbitrary_cover_dp"] += 1
        stats["cases"] += 1
        stats["frames"] += len(rows)
        stats["zero"] += sum(0 in row[1:] for row in rows)
        stats["superset"] += sum(x != y for x, y in zip(a.crows, a.floor_rows))
        events.update(a.stats)
    for values in product((Q(1, 4), 1, 6, 10), repeat=3):
        rows = weighted([*values, None, None])
        both = [Prefix(jumps=flag) for flag in (False, True)]
        for row in rows:
            assert both[0].advance(row) == both[1].advance(row)
            for key in ("H0", "H1", "loss", "area", "built", "paid", "P", "cost"):
                assert getattr(both[0], key) == getattr(both[1], key)
        stats["direct_vs_jumps"] += 1
    assert all(events[k] for k in ("replace", "packet_chain", "final_packet",
               "kept_ghost", "drop_ghost", "rescan", "take_sleep", "fired_loss"))
    assert stats["through_read"] and stats["through_write"]
    return {"checks": dict(stats), "events": dict(events),
            "build": str(BUILD), "read": str(READ)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    path = Path(__file__).with_name("prefix.json")
    result = run()
    if parser.parse_args().save:
        path.write_text(json.dumps(result, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
