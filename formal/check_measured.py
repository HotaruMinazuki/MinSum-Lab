"""Check the compressed finite-observation runner, including LSM projection."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from random import Random
import subprocess

from sim import Decay, KV, cover_dp, frames, optimum, ratio, run, score, verify_kv_reads
from sim.measured import Measured, precision, quote


def cases(n, seed):
    for word in product(((), (0,), (2,), (5,)), repeat=3):
        yield "fixed", list(word), False
    yield "fixed", [(), (10**120, F(1, 10**90)), (), (1,), (), ()], True
    yield "fall", [(Decay(32, ((3, 1), (4, 0))),), (2,), (), (1,), ()], False
    yield "lsm", [(KV(7, 6), KV.delete(7, 0)), (KV(2, 2, 3, 0),), (),
                  (KV(7, 3),), (KV.delete(2, 1),), ()], True
    rng = Random(seed)
    for j in range(n):
        kind = ("fixed", "fall", "lsm")[j % 3]
        xs = []
        for t in range(1, rng.randrange(2, 9)):
            batch = []
            for _ in range(rng.choice((0, 0, 1, 1, 1, 2, 3))):
                w = F(rng.choice((0, 1, 2, 3, 4, 7, 13, 40, 94)), rng.choice((1, 2, 3, 7)))
                if kind == "lsm":
                    k = rng.randrange(3)
                    x = KV.delete(k, w) if rng.randrange(4)==0 else KV(k, w, t+rng.randrange(5), w/5)
                elif kind == "fall":
                    x = Decay(w, ((t+1, w/2), (t+3, 0)))
                else:
                    x = w
                batch.append(x)
            xs.append(batch)
        yield kind, xs, bool(j % 2)


def check_measured(directory, lean, env, n, seed):
    summary, digest = Counter(), sha256()
    inputs, expected = [], []
    largest = {}
    for kind, xs, upper in cases(n, seed):
        static, lsm = kind=="fixed", kind=="lsm"
        policy = Measured(static, upper)
        out = run(xs, policy)
        opt = optimum(xs, fast=False).cost
        if sum(map(len, xs)) <= 3:
            assert cover_dp(xs).cost == opt
            summary["powerset_dp"] += 1
        if lsm:
            summary["point_queries"] += verify_kv_reads(xs, out.covers)
        if static:
            ok = out.cost <= 3*opt and out.build <= 2*opt
        else:
            # Compare to 2+sqrt(3) without rounding to a floating-point value.
            ok = max(0, out.cost-2*opt)**2 <= 3*opt**2
        if not ok or opt > out.cost:
            raise AssertionError((kind, xs, opt, out))
        keys, rows = [], []
        for f, batch in zip(frames(xs), xs, strict=True):
            keys.extend([x.key for x in batch] if lsm else range(len(keys),len(keys)+len(batch)))
            q = precision(f.t, len(keys))
            values = []
            for x, price in enumerate(f.sizes):
                z = quote(price, q, static, upper)
                if not f.latest >> x & 1:
                    # Must be ignored, regardless of value.
                    z = 10**60+x
                    summary["stale_perturbations"] += 1
                values.append(f"{keys[x]}:{z}")
            rows.append(" ".join(values) or ".")
        mode = "L|" if lsm else "F|"
        inputs.append(mode + ";".join(rows))
        expected.append((xs, out.covers, out.cost))
        r = ratio(out.cost, opt)
        if kind not in largest or r > F(largest[kind]["ratio"]):
            largest[kind] = dict(ratio=str(r), opt=str(opt), cost=str(out.cost), index=len(inputs)-1)
        summary[kind] += 1
        summary["wakes"] += policy.events
        if len(xs)>1 and len(inputs)%7==0:
            j = len(xs)//2
            inputs.append(mode + ";".join(rows[:j]))
            expected.append((xs[:j], out.covers[:j], score(xs[:j], out.covers[:j]).cost))
            summary["prefixes"] += 1
    lines = []
    for start in range(0, len(inputs), 256):
        data = "\n".join(inputs[start:start+256])+"\n"
        proc = subprocess.run([lean, "-j1", "--run", "TrimRunner.lean"], cwd=directory, env=env,
                              input=data.encode("ascii"), capture_output=True)
        if proc.returncode:
            raise RuntimeError((proc.stdout+proc.stderr).decode(errors="replace")[-1500:])
        lines.extend(proc.stdout.decode("ascii").splitlines())
    for i, (line, (xs, covers, cost)) in enumerate(zip(lines, expected, strict=True)):
        actual = tuple(tuple(map(int, row.split(","))) if row else () for row in line.split(";"))
        if (list(map(sorted, actual)) != list(map(sorted, covers)) or
                score(xs, actual).cost != cost):
            raise AssertionError((i, inputs[i], actual, covers))
        digest.update((line+"\n").encode("ascii"))
        summary["traces"] += 1
        summary["frames"] += len(actual)
    return dict(counts=summary, frames_sha256=digest.hexdigest(), seed=seed, largest_observed=largest)
