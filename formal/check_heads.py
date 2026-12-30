"""Replay machine-checked compaction tasks with an external file ledger."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import subprocess
from math import ceil

from sim import frames, KV, optimum, ratio, union
from sim.measured import Measured, precision
from sim.resident import headed, resident_dp
from sim.owners import solve
from sim.cold import Cold, quote, within_bound
from check_measured import cases


def vectors(n, seed):
    for actions in product(((), (KV(0, 4),), (KV.delete(0, 0),), (KV(1, 2, 3, 1),)), repeat=3):
        yield actions
    yield [(KV(0, 4), KV(0, 3)), (KV.delete(0, 1), KV(1, 1)), (), (KV(0, 9),), ()]
    for kind, xs, _ in cases(3*n, seed):
        if kind=="lsm":
            yield xs


def request(xs, mode="legacy", upper=False):
    keys, rows = [], []
    for f, b in zip(frames(xs), xs, strict=True):
        keys.extend(x.key for x in b)
        d = precision(f.t, len(keys))
        enc = []
        for x, w in enumerate(f.sizes):
            # Throw from the driver on a stale read. Old keys are also unavailable.
            z = 0
            if f.latest >> x & 1:
                z = 1 + (quote(w, d, upper=upper, standard=(mode=="packed")) if mode!="legacy" else 2*d*w//3)
            enc.append(f"{keys[x] if x>=len(keys)-len(b) else 999999}:{z}")
        rows.append(" ".join(enc) or ".")
    return ";".join(rows)


def replay(xs, line, counts, mode="legacy", upper=False, tariff=headed):
    policy = Cold(standard=(mode=="packed")) if mode!="legacy" else Measured()
    prior_files = counts["new_files"]
    batches = 0
    previous = {}
    cost = 0
    for f, batch, row in zip(frames(xs), xs, line.split(";"), strict=True):
        batches += int(bool(batch))
        grid, directory, prices, handles, jobs = row.split("|")
        grid = int(grid)
        assert grid == precision(f.t, len(f.sizes))
        assert int(directory) == int(prices) == f.latest.bit_count()
        if mode!="legacy":
            asked = set()
            def price(i):
                assert f.latest >> i & 1 and i not in asked
                asked.add(i)
                return f.sizes[i]
            predicted = policy.step((r.key for r in batch), price, upper=upper)
            assert policy.latest == f.latest and len(asked) == f.latest.bit_count()
            expected = {p.target: p for p in predicted}
            virtual = tuple(expected)
            counts["current_quotes"] += len(asked)
        else:
            virtual = policy.observe(f.batch, [2*grid*f.global_weight(1 << x)//3 for x in range(len(f.sizes))])
        current = {}
        tasks = {}
        for job in jobs.split(",") if jobs else []:
            target, fresh, files = job.split(":")
            assert int(target) not in tasks
            tasks[int(target)] = int(fresh), tuple(map(int, files.split("+"))) if files else ()
        used = set()
        for entry in handles.split(",") if handles else []:
            h, stored, reuse = map(int, entry.split(":"))
            assert h not in current
            if mode!="legacy":
                predicted = expected[h]
                assert (stored, reuse) == (predicted.stored, predicted.reuse)
                if not reuse:
                    fresh, sources = tasks[h]
                    assert int(predicted.batch) == fresh
                    assert sorted(predicted.sources) == sorted(sources)
            if reuse:
                assert reuse in previous and reuse not in used
                payload, blocks = previous[reuse]
                assert payload & ~h == 0
                used.add(reuse)
                counts["reuse"] += 1
            else:
                fresh, sources = tasks.pop(h)
                assert bool(fresh) == bool(f.batch & h & f.latest)
                payload = f.batch if fresh else 0
                for g in sources:
                    assert g in previous and g not in used
                    old, old_blocks = previous[g]
                    assert old & f.latest & h
                    cost += old_blocks
                    counts["source_blocks"] += old_blocks
                    counts["scans"] += 1
                    used.add(g)
                    payload |= old
                payload &= f.latest
                blocks = tariff(f.global_weight(payload))
                cost += blocks
                counts["new_files"] += 1
                counts["output_blocks"] += blocks
            assert stored == payload.bit_count()
            assert payload & f.latest == h & f.latest != 0
            current[h] = payload, blocks
        assert not tasks
        assert sorted(current) == sorted(h for h in virtual if h & f.latest)
        assert union(v[0] for v in current.values()) & f.latest == f.latest
        cost += len(current)
        counts["probes"] += len(current)
        counts["frames"] += 1
        previous = current
        assert counts["new_files"]-prior_files <= 2*batches
    return cost


def check_heads(directory, lean, env, n, seed, *, mode="legacy"):
    assert mode in ("legacy", "broad", "packed")
    traces = list(vectors(n, seed))
    lines = []
    for i in range(0, len(traces), 256):
        data = "\n".join(request(trace, mode, bool(j%2))
                         for j, trace in enumerate(traces[i:i+256], i))+"\n"
        proc = subprocess.run([lean, "-j1", "--run", "HeadsRunner.lean"], cwd=directory,
                              env=env, input=data.encode("ascii"), capture_output=True)
        if proc.returncode or proc.stderr:
            raise RuntimeError((proc.stdout+proc.stderr).decode(errors="replace")[-1500:])
        lines.extend(proc.stdout.decode("ascii").splitlines())
    counts, digest, worst = Counter(), sha256(), None
    for index, (xs, line) in enumerate(zip(traces, lines, strict=True)):
        try:
            before = counts.copy()
            cost = replay(xs, line, counts, mode, bool(index%2))
        except Exception as exc:
            raise AssertionError((index, request(xs, mode, bool(index%2)), line)) from exc
        # Only the standard tariff uses the opponent's rounded birth bill.
        opt = optimum(xs, fast=False).cost
        assert solve(xs).cost == opt
        off = solve(xs, headed).cost
        assert off <= cost
        if mode == "packed":
            for tariff in (headed, ceil):
                if tariff is headed:
                    stats, online, best = counts-before, cost, off
                else:
                    stats = Counter()
                    online = replay(xs, line, stats, mode, bool(index%2), ceil)
                    best = solve(xs, ceil).cost
                    counts["rounded_dp"] += 1
                assert stats["source_blocks"] <= stats["output_blocks"] <= 3*best
                assert stats["output_blocks"] + stats["probes"] <= 4*best
                assert best <= online <= 7*best
        elif mode == "broad":
            assert within_bound(cost, opt) and within_bound(cost, off)
        else:
            assert cost <= 9*opt and cost <= 9*off
        counts["owner_dp"] += 1
        if sum(map(len, xs)) <= 3:
            assert resident_dp(xs)[0] == off
            assert resident_dp(xs, block=lambda z: z)[0] == opt
            counts["resident_dp"] += 1
        r = ratio(cost, off)
        if not worst or r > F(worst["ratio"]):
            worst = dict(index=index, ratio=str(r), online=cost, offline=off)
        counts["traces"] += 1
        digest.update((line+"\n").encode("ascii"))
    return dict(counts=counts, actions_sha256=digest.hexdigest(), seed=seed,
                largest_observed_vs_headed_resident=worst)
