"""Replay machine-checked compaction tasks with an external file ledger."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import subprocess

from sim import frames, KV, optimum, ratio, union
from sim.measured import Measured, precision
from sim.resident import headed, resident_dp
from check_measured import cases


def vectors(n, seed):
    for actions in product(((), (KV(0, 4),), (KV.delete(0, 0),), (KV(1, 2, 3, 1),)), repeat=3):
        yield actions
    yield [(KV(0, 4), KV(0, 3)), (KV.delete(0, 1), KV(1, 1)), (), (KV(0, 9),), ()]
    for kind, xs, _ in cases(3*n, seed):
        if kind=="lsm":
            yield xs


def request(xs):
    keys, rows = [], []
    for f, b in zip(frames(xs), xs, strict=True):
        keys.extend(x.key for x in b)
        d = precision(f.t, len(keys))
        enc = []
        for x, w in enumerate(f.sizes):
            # Throw from the driver on a stale read. Old keys are also unavailable.
            z = 1 + 2*d*w//3 if f.latest >> x & 1 else 0
            enc.append(f"{keys[x] if x>=len(keys)-len(b) else 999999}:{z}")
        rows.append(" ".join(enc) or ".")
    return ";".join(rows)


def replay(xs, line, counts):
    policy = Measured()
    previous = {}
    cost = 0
    for f, row in zip(frames(xs), line.split(";"), strict=True):
        grid, directory, prices, handles, jobs = row.split("|")
        grid = int(grid)
        assert grid == precision(f.t, len(f.sizes))
        assert int(directory) == int(prices) == f.latest.bit_count()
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
                blocks = headed(f.global_weight(payload))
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
    return cost


def check_heads(directory, lean, env, n, seed):
    traces = list(vectors(n, seed))
    lines = []
    for i in range(0, len(traces), 256):
        data = "\n".join(map(request, traces[i:i+256]))+"\n"
        proc = subprocess.run([lean, "-j1", "--run", "HeadsRunner.lean"], cwd=directory,
                              env=env, input=data.encode("ascii"), capture_output=True)
        if proc.returncode or proc.stderr:
            raise RuntimeError((proc.stdout+proc.stderr).decode(errors="replace")[-1500:])
        lines.extend(proc.stdout.decode("ascii").splitlines())
    counts, digest, worst = Counter(), sha256(), None
    for index, (xs, line) in enumerate(zip(traces, lines, strict=True)):
        try:
            cost = replay(xs, line, counts)
        except Exception as exc:
            raise AssertionError((index, request(xs), line)) from exc
        # The scaled proof in fact bounds twice the output plus probes
        # by nine times even the *unrounded* paper comparator.
        opt = optimum(xs, fast=False).cost
        if cost > 9*opt:
            raise AssertionError((index, xs, cost, opt))
        if sum(map(len, xs)) <= 3:
            off, _ = resident_dp(xs)
            assert off <= cost <= 9*off
            raw, _ = resident_dp(xs, block=lambda z: z)
            assert raw == opt
            counts["resident_dp"] += 1
            r = ratio(cost, off)
            if not worst or r > F(worst["ratio"]):
                worst = dict(index=index, ratio=str(r), online=cost, offline=off)
        counts["traces"] += 1
        digest.update((line+"\n").encode("ascii"))
    return dict(counts=counts, actions_sha256=digest.hexdigest(), seed=seed,
                largest_observed_vs_headed_resident=worst)
