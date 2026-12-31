"""Rational event, offline-cover and KV audits of the relay scheduler."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
from random import Random

from check_paired import as_batches, score, cover_dp, random_rows
from check_served_dynamic import adverse
from relay import RelayLSM, run, within_golden_charge
from sim import KV, frames, verify_kv_reads


def repeat_transfer():
    rows = []
    for t in range(104):
        row = (31 if t < 70 else 1,)
        if t >= 1:
            row += (100,)
        if t >= 70:
            row += (12 if t < 89 else 1,)
        if t >= 89:
            row += (5 if t < 96 else 0,)
        rows.append(row)
    return rows


def histories():
    yield from adverse()
    yield "repeat", repeat_transfer()
    rng = Random(576144)
    for _ in range(640):
        yield None, list(random_rows(rng, rng.randrange(5, 18), False))
    for first, extra, tail in product((4, 6, 8), (1, 2, 3), (0, Q(1, 11), 1)):
        # Vary handling of ties, mass reaching zero, and external takeovers.
        yield None, [(first,)] + [(first, 2*first)]*2 + [
            (tail, 2*first, extra) for _ in range(first+2)] + [
            (0, 2*first, tail) for _ in range(first+4)]


def check_ratio(a, opt):
    assert a >= opt and within_golden_charge(a-3*opt, opt)


def audit():
    tally, kv, example = Counter(), Counter(), {}
    for name, rows in histories():
        policy, path = run(rows)
        result = score(as_batches(rows, False), path)
        assert policy.cost == result.cost
        assert policy.cost <= 3*(policy.B0+policy.S)+policy.G+policy.loss
        if len(policy.weights) <= 3:
            opt = cover_dp(as_batches(rows, False)).cost
            assert policy.B0+policy.S+policy.G <= opt
            check_ratio(result.cost, opt)
            tally["exact_cover"] += 1
        tally.update(policy.stats)
        tally["traces"] += 1
        if name == "repeat":
            assert [e[0] for e in policy.records] == ["forward", "forward", "normal"]
            example = {"cost": str(policy.cost), "loss": str(policy.loss),
                       "events": [list(map(str, x)) for x in policy.records]}

    def replay(xs):
        algorithm = RelayLSM()
        path = [algorithm.next_frame(f) for f in frames(xs)]
        result = score(xs, path)
        assert result.cost <= algorithm.virtual.cost
        kv["gets"] += verify_kv_reads(xs, path)
        kv["traces"] += 1
        kv["steps"] += len(xs)
        if len(algorithm.virtual.weights) <= 3:
            check_ratio(result.cost, cover_dp(xs).cost)
            kv["exact_cover"] += 1

    for seq in product((None, KV("x", 5), KV("x", 3, expires=3, tombstone=1),
                        KV.delete("x", 0), KV("y", 11)), repeat=3):
        replay((*seq, None, None))
    rng = Random(592143)
    for _ in range(240):
        xs = []
        for t in range(1, 15):
            batch = []
            for j in range(rng.choice((0, 0, 1, 1, 2))):
                key = rng.randrange(4)
                size = rng.choice((0, 1, 2, 5, 13))
                batch.append(KV.delete(key, size) if rng.randrange(4) == 0 else
                             KV(key, size, expires=t+rng.randrange(6),
                                tombstone=rng.randrange(size+1), value=str((t, j))))
            xs.append(tuple(batch))
        replay(xs)
    assert all(tally[k] for k in ("forward_paid", "normal_paid", "forward_live",
                                  "multi_stage", "tie_admitted", "archived"))
    return {"decreasing": dict(tally), "lsm": dict(kv), "repeat": example}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    result = audit()
    path = Path(__file__).with_name("relay.json")
    if parser.parse_args().save:
        path.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
