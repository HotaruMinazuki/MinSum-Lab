"""Controlled, drained file-picking comparison on a fresh RocksDB. Use python -m picking.replay."""

import argparse
import hashlib
import json
from pathlib import Path
from random import Random
import tempfile
from time import perf_counter_ns

from .native import DB, Library, key
from .stable import Stable, ranked, optimum

WIDTH = 4
POLICIES = ("auto_mor", "auto_rr", "mor", "refined", "stable", "payload_opt")


def instances():
    rng = Random(7421)
    yield "hot_small", (128, 64), 1, (0,) + (1,) * 32
    yield "hot_large", (128, 64), 1, (1,) + (0,) * 32
    yield "alternating", (128, 64), 1, (0, 1) * 18
    yield "rotate", (128, 64, 96), 2, (0, 1, 2) * 15
    sizes = (96, 128, 80, 64, 144)
    yield "uniform", sizes, 2, tuple(rng.randrange(5) for _ in range(64))
    yield "skew", sizes, 2, tuple(rng.choices(range(5), weights=[1, 1, 2, 10, 2], k=64))
    yield "phase", sizes, 2, (1, 4) + (3, 2) * 12 + (0, 4) * 12 + (2, 1) * 12
    yield "equal", (80,) * 5, 2, tuple(rng.randrange(5) for _ in range(64))


def check_layout(db, sizes, expected=None):
    upper, lower = {}, {}
    rows = db.files()
    for level, lo, hi, nbytes, entries, name in rows:
        table = {1: upper, 2: lower}.get(level)
        if not (
            lo == hi
            and table is not None
            and lo not in table
            and entries == (WIDTH if level == 1 else sizes[lo])
        ):
            raise AssertionError((name, rows))
        table[lo] = nbytes
    if set(lower) != set(range(len(sizes))) or (
        expected is not None and set(upper) != expected
    ):
        raise AssertionError((rows, expected))
    return upper, lower


def run(lib, job, policy, parent):
    name, sizes, k, trace = job
    # All labels have exactly WIDTH fresh records in L1, and sizes[i] records in L2.
    costs = tuple((WIDTH, WIDTH, x) for x in sizes)
    legal = lambda S: len(S) <= k
    picker = Stable(costs, legal)
    reference, best = optimum(trace, costs, legal)
    ticks = [0] * len(sizes)
    prior = set()
    choices, upper_costs, times = [], [], []
    payload = 0
    after_update_sizes = []
    with tempfile.TemporaryDirectory(dir=parent) as root:
        path = Path(root, "db")
        # Build disjoint SSTs by trivial moves into L2. This phase is identical for all.
        with DB(lib, path, 8200) as db:
            for i, n in enumerate(sizes):
                db.update(i, n, 0)
            check_layout(db, sizes, set())
            initial = db.stats()
            db.verify(sizes, ticks, WIDTH)
        # Auto pickers use an L1 budget between k and k+1 files. In controlled
        # replay, defer only L1->L2 to this loop, immediately at k+1 live files.
        threshold = k * 5240 + 2600
        auto = policy.startswith("auto_")
        pri = 4 if policy == "auto_rr" else 3
        with DB(lib, path, threshold if auto else 2 << 20, pri) as db:
            check_layout(db, sizes, set())
            before = db.stats()
            for tick, i in enumerate(trace, 1):
                start = perf_counter_ns()
                db.update(i, WIDTH, tick)
                ticks[i] = tick
                payload += WIDTH * (1 + (i in prior))
                entered = prior | {i}
                if auto:
                    upper, lower = check_layout(db, sizes)
                    if not upper.keys() <= entered:
                        raise AssertionError(("auto", entered, upper))
                    victims = tuple(sorted(entered - upper.keys()))
                else:
                    upper, lower = check_layout(db, sizes, entered)
                    if policy == "stable":
                        victims = tuple(picker.request(i))
                    elif policy == "payload_opt":
                        victims = best[tick - 1]
                    elif len(entered) > k:
                        victims = (ranked(upper, lower, policy == "refined"),)
                    else:
                        victims = ()
                    for j in victims:
                        db.drain(j)
                if len(victims) != max(0, len(entered) - k):
                    raise AssertionError((tick, policy, entered, victims))
                payload += sum(sizes[j] for j in victims)
                prior = entered - set(victims)
                upper, lower = check_layout(db, sizes, prior)
                if any(abs(v - 5240) > 120 for v in upper.values()):
                    raise AssertionError(("L1 calibration", upper))
                choices.append(victims)
                upper_costs.append(sum(upper.values()))
                times.append(perf_counter_ns() - start)
            live = db.stats()
            db.verify(sizes, ticks, WIDTH)
            for j in sorted(prior):
                db.drain(j)
                payload += sizes[j]
            _, lower = check_layout(db, sizes, set())
            end = db.stats()
            db.verify(sizes, ticks, WIDTH)
            after_update_sizes = [lower[i] for i in range(len(sizes))]
        with DB(lib, path, threshold) as db:
            check_layout(db, sizes, set())
            db.verify(sizes, ticks, WIDTH)
    if payload < reference or (policy == "payload_opt" and payload != reference):
        raise AssertionError((policy, payload, reference))
    diff = [x - y for x, y in zip(end, before)]
    if any(q < 0 for q in diff) or end[0] != live[0]:
        raise AssertionError((before, live, end))
    return dict(
        case=name,
        policy=policy,
        sizes=sizes,
        cap=k,
        trace=trace,
        build_stats=initial,
        l1_trigger=threshold if auto else None,
        picks=choices,
        peak_l1_settled=max(upper_costs, default=0),
        terminal=sorted(prior),
        final_l2_bytes=after_update_sizes,
        payload_records=payload,
        payload_opt_records=reference,
        logical_bytes=len(trace) * WIDTH * (1024 + len(key(0, 0))),
        flush=diff[0],
        compaction=live[1] - before[1],
        drain=end[1] - live[1],
        compaction_read=diff[2],
        wal=diff[3],
        elapsed_ns=times,
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("library", type=Path)
    ap.add_argument("--output", required=True, type=Path)
    ap.add_argument("--temp", type=Path)
    ap.add_argument("--case", choices=[j[0] for j in instances()])
    args = ap.parse_args()
    lib = Library(args.library)
    sha = hashlib.sha256(args.library.read_bytes()).hexdigest()
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        for job in instances():
            if args.case and job[0] != args.case:
                continue
            for policy in POLICIES:
                row = run(lib, job, policy, args.temp)
                row["library_sha256"] = sha
                print(json.dumps(row, separators=(",", ":")), file=out, flush=True)
                print(
                    row["case"],
                    policy,
                    row["payload_records"],
                    row["flush"] + row["compaction"] + row["drain"],
                    flush=True,
                )


if __name__ == "__main__":
    main()
