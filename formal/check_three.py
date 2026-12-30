"""Exercise the Lean rational controller. Score paths with the independent simulator."""
from collections import Counter
from fractions import Fraction as F
import hashlib
from itertools import product
from math import lcm
import random
import subprocess

from sim import score, opt_cost, ratio


def inputs(n, seed):
    # Zero price and an empty step must be distinguished.
    for k in range(1, 6):
        for word in product(((), (0,), (1,), (4,)), repeat=k):
            yield "enumerated", word, 1
    yield "cascade", [(F(2),), (F(26, 5),), (F(21, 20),), (F(21, 10),),
                      (F(101, 100),), (F(9, 10),)], 1
    yield "huge", [(0, F(2*10**120+1, 10**120)), (), (F(7, 13),), (), (0,)], 1
    rng = random.Random(seed)
    for i in range(n):
        xs = []
        for _ in range(rng.randint(1, 19)):
            xs.append(tuple(F(rng.choice((0, 0, 1, 2, 3, 7, 11, 41, 247)),
                              rng.choice((1, 2, 3, 5, 7)))
                            for _ in range(rng.choice((0, 0, 1, 1, 1, 2, 3)))))
        yield "random", xs, 1
        if i % 8 == 0:
            yield "alternate_denominator", xs, rng.choice((2, 3, 23, 97531))
            yield "prefix", xs[:(len(xs)+1)//2], 1


def check_three(directory, lean, env, n, seed):
    examples = list(inputs(n, seed))
    messages = []
    denominators = []
    for _, xs, scale in examples:
        rows = []
        q = 1
        for row in xs:
            tokens = []
            for x in row:
                q = lcm(q, x.denominator*scale)
                tokens.append(f"{x.numerator*scale}/{x.denominator*scale}")
            rows.append(" ".join(tokens) or ".")
        messages.append(";".join(rows))
        denominators.append(q)
    lines = []
    for i in range(0, len(messages), 384):
        raw = "\n".join(messages[i:i+384]) + "\n"
        proc = subprocess.run([lean, "-j1", "--run", "ThresholdRunner.lean"],
                              input=raw.encode("ascii"), cwd=directory, env=env, capture_output=True)
        if proc.returncode:
            raise RuntimeError((proc.stdout+proc.stderr).decode(errors="replace")[-1400:])
        lines.extend(proc.stdout.decode("ascii").splitlines())
    counts = Counter()
    digest = hashlib.sha256()
    highest = F(-1)
    witness = None
    previous = []
    for idx, (line, ex) in enumerate(zip(lines, examples, strict=True)):
        kind, xs, _ = ex
        amounts, rows = line.split("|")
        q, num = map(int, amounts.split())
        path = [tuple(map(int, f.split(","))) if f else () for f in rows.split(";")]
        alg = score(xs, path)
        opt = opt_cost(xs, fast=False)
        if q != denominators[idx] or alg.cost != F(num, q) or not opt <= alg.cost <= 3*opt:
            raise AssertionError((kind, idx, messages[idx], line, alg.cost, opt))
        if kind in ("alternate_denominator", "prefix") and path != previous[:len(xs)]:
            raise AssertionError(("prefix changed", messages[idx], path, previous))
        if ratio(alg.cost, opt) > highest:
            highest = ratio(alg.cost, opt)
            witness = dict(input=messages[idx], output=line, opt=str(opt), observed_ratio=str(highest))
        previous = path
        counts[kind] += 1
        counts["traces"] += 1
        counts["frames"] += len(xs)
        digest.update((line+"\n").encode("ascii"))
    return dict(counts=counts, seed=seed, frames_sha256=digest.hexdigest(), largest_observed=witness)
