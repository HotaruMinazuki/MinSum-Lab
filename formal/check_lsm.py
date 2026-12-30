"""Execute the verified LSM stream and independently compare all physical covers."""
from collections import Counter
from fractions import Fraction
import hashlib
import math
import random
import subprocess

from sim.deadline import Deadline
from sim.model import KV, frames, run


def scenarios(n, seed):
    yield [[], [], []]
    yield [[KV(0, 0)], [], [KV.delete(0, 0)], [KV(1, 5)], [], []]
    yield [[KV(0, 10, 3)], [KV(1, 10)], [KV(2, 1)], [], [], []]
    yield [[KV(7, Fraction(1, 10**24))], [], [], [KV.delete(7, 0)]]
    yield [[KV(0, Fraction(5, 3)), KV(0, Fraction(1, 2))],
           [KV(1, Fraction(3, 5), 3, Fraction(1, 11))], [], [KV.delete(1, 1)], []]
    rng = random.Random(seed)
    for _ in range(n):
        count = rng.choice((1, 2, 3, 6, 20))
        trace = []
        for t in range(1, rng.randrange(2, 24)):
            batch = []
            for _ in range(rng.choice((0, 0, 0, 1, 1, 1, 2, 3))):
                key = rng.randrange(count)
                price = Fraction(rng.choice((0, 1, 3, 11, 24, 42, 97, 351)), rng.choice((1, 2, 3, 5, 7)))
                mode = rng.randrange(5)
                if mode == 0:
                    batch.append(KV.delete(key, price))
                elif mode in (1, 2):
                    batch.append(KV(key, price, t+rng.randrange(6), price/rng.choice((2, 3, 5))))
                else:
                    batch.append(KV(key, price))
            trace.append(batch)
        yield trace


def check_lsm(directory, lean, env, n, seed):
    expected = []
    inputs = []
    summary = Counter()
    for trace in scenarios(n, seed):
        answer = run(trace, Deadline(), lift=True)
        summary["steps"] += len(trace)
        summary["traces"] += 1
        summary["builds"] += answer.builds
        keys = []
        rows = []
        q = 1
        for batch, f, c in zip(trace, frames(trace), answer.covers, strict=True):
            if sum(m.bit_count() for m in c) > f.universe.bit_count():
                summary["overlap_steps"] += 1
            for item in batch:
                summary["deletions"] += int(item.deleted)
                summary["expirations_in_trace"] += int(item.expires is not None and item.expires <= len(trace))
                summary["repeated_key_versions"] += int(item.key in keys)
                keys.append(item.key)
            values = []
            for key, val in zip(keys, f.sizes, strict=True):
                q = math.lcm(q, val.denominator)
                values.append(f"{key}:{val.numerator}:{val.denominator}")
            rows.append(" ".join(values) or ".")
        inputs.append(";".join(rows))
        expected.append((q, answer.cost, [sorted(c) for c in answer.covers]))
    lines = []
    for start in range(0, len(inputs), 128):
        data = "\n".join(inputs[start:start+128])+"\n"
        proc = subprocess.run([lean, "-j1", "--run", "LSMRunner.lean"], cwd=directory, env=env,
                              input=data.encode("ascii"), capture_output=True)
        if proc.returncode:
            raise RuntimeError(proc.stderr.decode(errors="replace")[:1200])
        lines.extend(proc.stdout.decode("ascii").splitlines())
    digest = hashlib.sha256()
    for idx, (line, target) in enumerate(zip(lines, expected, strict=True)):
        prices, path = line.split("|")
        q, num = map(int, prices.split())
        actual = q, Fraction(num, q), [sorted(map(int, row.split(","))) if row else []
                                       for row in path.split(";")]
        if actual != target:
            raise AssertionError(dict(index=idx, trace=inputs[idx], expected=target, actual=actual))
        digest.update((line+"\n").encode("ascii"))
    return dict(counts=summary, frames_sha256=digest.hexdigest(), seed=seed)
