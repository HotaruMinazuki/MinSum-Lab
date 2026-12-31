"""Independent prefix, cost, schedule and sorted data checks for Incremental."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import itertools
import json
from pathlib import Path
import random

from .deadline import Deadline
from .exact import cover_dp, opt_cost
from .incremental import Incremental
from .model import frames


HERE = Path(__file__).with_name("logs") / "incremental.json"


def check_windows(jobs, c, counts):
    """For every relevant interval calculate demand, independently of EDF."""
    lanes = defaultdict(list)
    for _, start, end, rank, _, mass, _, _ in jobs:
        index = -1 if rank == 1 else (rank.bit_length() - 2) // c.group_bits
        lanes[index].append((start + rank // 2, end, mass * 2))
    for group in lanes.values():
        for l in {x for x, _, _ in group}:
            total = 0
            for start, end, work in sorted(group, key=lambda e: e[1]):
                if start >= l:
                    total += work
                    counts["window_tests"] += 1
                    assert total <= c.cap * (end - l)


def check_trace(xs, B, counts, *, width=1, speed=1, pace=8, brute=False,
                exact=True, deep=True, digest=None):
    c = Incremental(B, width=width, speed=speed, pace=pace)
    xs = tuple(xs)
    data = []
    expected = 0
    all_jobs = []
    external = {}
    ns = []
    peaks = Counter()
    interruptions = 0
    scheduled = 0
    actual_jobs = 0
    credits = 0
    reference = Deadline(skip=False)
    source_cost = 0
    old = set()
    ref_frames = iter(frames(xs))
    for i, w in enumerate(xs):
        # Unique integers; interleave keys across batches.
        arrival = sorted(((expected + j) * 65537) % 2147483647 for j in range(w or 0))
        expected += w or 0
        if deep:
            data.extend(arrival)
            f = next(ref_frames)
            reference.advance(i + 1, f.batch, f.weight)
            now = set(reference.files)
            source_cost = sum(f.weight(u) for u in now - old)
            old = now
        step = c.tick(arrival)
        if w:
            ns.append(w)
        counts["frames"] += 1
        assert step.t == i
        assert step.births == (w or 0)
        if deep:
            assert sorted(s.size for s in c.front.values()) == sorted(f.weight(u) for u in old)
            assert source_cost == step.virtual_build
            v = sorted(s.size for s in c.front.values())
            prefix = 0
            for x in v:
                prefix += x
                assert prefix <= (B + 2) * x
                counts["packing_tests"] += 1
        if digest is not None:
            digest.update(repr((step.t, w, step.issued, step.work, step.files)).encode("ascii"))
        costs = 0
        wait_max = 0
        for job in step.issued:
            t, start, due, rank, uid, size, arity, final = job
            actual_jobs += 1
            assert t == i and start < due and rank <= max(1, len(ns))
            assert 2 <= arity <= c.G + 1
            assert uid not in external
            external[uid] = [job, 0, 0]
            wait_max += (due - t - 1) * (arity - 1)
            costs += size
            counts["jobs"] += 1
            counts["intermediate_jobs"] += int(not final)
            if deep:
                all_jobs.append(job)
        assert costs * width <= (width + 3) * step.virtual_build
        assert wait_max * speed <= 4 * step.virtual_build
        scheduled += costs
        credits += wait_max
        assert sum(x[1] for x in step.work) == step.source_reads
        assert sum(x[2] for x in step.work) == step.merge_writes
        for uid, r, n in step.work:
            entry = external[uid]
            entry[1] += r
            entry[2] += n
            assert entry[0][0] <= i < entry[0][2]
            assert 0 <= entry[2] <= entry[1] <= entry[0][5]
        for uid in step.finished:
            job, reads, writes = external.pop(uid)
            assert job[5] == reads == writes
        pending = sum(job[6] - 1 for job, _, _ in external.values())
        assert step.files == step.virtual_files + pending
        assert step.pending == len(external)
        assert all(t[0][2] > i + 1 for t in external.values())
        if step.pending:
            counts["unfinished_prefixes"] += 1
        if any(r + n for _, r, n in external.values()):
            interruptions += 1
        lane_count = 1 + ((max(1, len(ns)).bit_length() - 1 + c.group_bits - 1)
                          // c.group_bits)
        assert len(step.lane_load) <= lane_count
        assert max(step.lane_load.values(), default=0) <= c.cap
        assert step.moved <= B + c.cap * lane_count
        assert sum(s.size for s in c.visible()) == expected
        scratch = sum(r for _, r, _ in external.values())
        assert scratch <= expected
        if deep:
            assert {j.out.number for j in c.queued()} == set(external)
            for s in c.visible():
                assert len(s.rows) == s.size and s.rows == sorted(s.rows)
            assert sorted(v for s in c.visible() for v in s.rows) == sorted(data)
            assert scratch == sum(len(j.heads) + len(j.out.rows) for j in c.queued())
        assert c.total["probes"] <= c.total["virtual_files"] + credits
        assert c.total["source_reads"] <= scheduled
        assert c.total["merge_writes"] <= scheduled
        for k, z in (("moves", step.moved), ("visible", step.files),
                     ("pending", step.pending), ("scratch", scratch),
                     ("lane", max(step.lane_load.values(), default=0)),
                     ("virtual_peak_write", step.virtual_build)):
            peaks[k] = max(peaks[k], z)
        if deep and exact:
            opt = opt_cost(xs[:i + 1])
            if brute and len(ns) <= 3:
                assert cover_dp(xs[:i + 1]).cost == opt
                counts["arbitrary_cover_checks"] += 1
            assert c.total["virtual_build"] + 2 * expected <= 4 * opt
            assert c.total["virtual_files"] <= opt
            bound = 9 + Fraction(24, width) + Fraction(16, speed)
            assert c.total["cost"] <= bound * opt
            counts["exact_prefixes"] += 1
    if deep:
        check_windows(all_jobs, c, counts)
    if exact:
        opt = opt_cost(xs)
        assert c.total["cost"] <= (9 + Fraction(24, width) + Fraction(16, speed)) * opt
        counts["exact_traces"] += 1
    counts["traces"] += 1
    counts["partial_copy_prefixes"] += interruptions
    if expected:
        assert sorted(v for s in c.visible() for v in s.rows) == sorted(
            (j * 65537) % 2147483647 for j in range(expected))
    assert c.total["cost"] == sum(c.total[x] for x in
                                   ("births", "source_reads", "merge_writes", "probes"))
    result = dict(totals=dict(c.total), peaks=dict(peaks), final_pending=c.pending,
                  jobs=actual_jobs, incomplete_copies=interruptions)
    if exact:
        result["opt"] = opt
    return result

def run():
    if not __debug__:
        raise RuntimeError("assertions are required")
    counts = Counter()
    digest = sha256()
    worst = (Fraction(0), {})
    for B, alphabet, limit in ((1, (None, 1), 9), (3, (None, 1, 2, 3), 5)):
        for xs in itertools.product(alphabet, repeat=limit):
            report = check_trace(xs, B, counts, brute=True, digest=digest)
            opt = report["opt"]
            frac = Fraction(report["totals"]["cost"], opt or 1)
            if frac > worst[0]:
                worst = (frac, dict(xs=xs, B=B, cost=report["totals"]["cost"], opt=opt))
    rng = random.Random(583941)
    for _ in range(340):
        B = rng.choice((1, 2, 3, 4, 7, 8, 15, 16, 31, 64))
        p = rng.choice((1, 2, 4, 6, 8, 480))
        h = rng.choice((1, 1, 1, 2, 3))
        k = rng.choice((1, 1, 1, 2, 4))
        length = rng.randint(20, 61)
        xs = [rng.choice((None, None, 1, B, rng.randint(1, B))) for _ in range(length)]
        report = check_trace(xs, B, counts, width=h, speed=k, pace=p, digest=digest)
        opt = report["opt"]
        frac = Fraction(report["totals"]["cost"], opt or 1)
        if frac > worst[0]:
            worst = (frac, dict(xs=xs, B=B, pace=p, width=h, speed=k,
                                cost=report["totals"]["cost"], opt=opt))
    runs = {}
    for n, B in ((127, 1), (192, 2), (192, 7), (180, 32), (110, 160)):
        xs = [B if i % 11 else 1 for i in range(n)] + [None] * (3 * n)
        runs[f"tail_{B}"] = check_trace(xs, B, counts, deep=False, digest=digest)
    for name, xs, B, pace in (
        ("dense_first", [1] * 7000 + [None] * 10000, 1, 8),
        ("dense_unpaced", [1] * 7000 + [None] * 10000, 1, 480),
        ("dense_stopped", [1] * 7000, 1, 8),
        ("bursts", ([7] * 211 + [None] * 169 + [1, None] * 8) * 32, 7, 8),
        ("spaced", [1, None, None, None, None] * 3400, 1, 8),
        ("tall", [1 << (i % 10) if i % 17 else None for i in range(800)], 512, 8),
        ("forced_catchup", [1] * 4000 + [None] * 5000, 1, 1),
    ):
        runs[name] = check_trace(xs, B, counts, pace=pace, exact=False, deep=False,
                                 digest=digest)
    c = Incremental(3)
    for xs in ((1, 2, 3, 4), (2, 1)):
        try:
            c.tick(xs)
        except ValueError:
            assert c.planner.time == 0
        else:
            raise AssertionError("invalid data accepted")
    for i in range(200):
        c.tick([4, 4, 4] if i % 2 == 0 else ())
    assert sorted(y for s in c.visible() for y in s.rows) == [4] * 300
    assert runs["dense_stopped"]["final_pending"] > 0
    return dict(counts=dict(counts), actions_sha256=digest.hexdigest(),
                largest_in_small_suites=worst[1], runs=runs)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--save", action="store_true")
    args = p.parse_args()
    result = run()
    if args.save:
        HERE.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(HERE.read_text("utf8"))
    print(result["counts"], result["actions_sha256"])


if __name__ == "__main__":
    main()
