"""Prefix and capacity checks for both current-head incremental variants."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random

from .bucket_lsm import BucketLSM, nominal
from .model import KV
from .owners import Owners
from .phased import Phased
from .resident import resident_dp

LOG = Path(__file__).with_name("logs") / "buckets.json"


def audit(c, frame, counts, records, deep, digest):
    k = len(c.heads)
    B = c.B
    virtual = nominal(c.planner)
    assert virtual.keys() == c.groups.keys()
    assert all(virtual[i] >= len(g) for i, g in c.groups.items())
    packed = 0
    for x in sorted(v for v in virtual.values() if v):
        packed += x
        assert packed <= (B + 2) * x
    owners = set()
    for i, obj in c.files.items():
        assert obj.owners and owners.isdisjoint(obj.owners)
        owners.update(obj.owners)
        assert (i in c.clean) == (2 * len(obj.owners) < len(obj.slots))
        if deep:
            assert list(obj.slots) == sorted(obj.slots)
            for key in obj.owners:
                assert c.heads[key].file == i
                assert obj.slots[key][0] == c.heads[key].serial
    assert owners == c.heads.keys()
    assert sum(map(len, c.groups.values())) == k
    assert sum(map(len, c.groups.values())) == len(set().union(*c.groups.values()))
    assert all(key in c.groups[h.slot] for key, h in c.heads.items())
    paid = sum(j.paid for j in c.clean.values())
    assert frame.stored - k - paid <= k
    assert frame.stored <= 3 * k
    assert frame.stored + frame.partial <= 39 * c.high_water + k
    assert frame.cleanup <= B and c.total["cleanup"] <= c.total["births"]
    assert all(n <= 18 * B for n in frame.loads.values())
    assert frame.moved <= 3 * B + 36 * B * max(1, (c.high_water // B).bit_length())
    assert all(len(v) <= 18 * B * q for q, v in c.open.items())
    assert all(sum(len(t.keys) + t.paid for t in tasks) <= 18 * B * q
               for q, tasks in c.work.items())
    assert sum(task[2] for task in frame.issued) <= 2 * frame.root_mass
    assert all((degree - 1) * q <= amount and 2 * degree <= 4 * (B + 2) + 2
               for _, q, amount, degree, _, _, _ in frame.issued)
    counts.update(frame.changes)
    counts["requests"] += len(frame.issued)
    counts["caps"] += sum(2 * z[1] <= z[4] for z in frame.issued)
    counts["nonempty_windows"] += sum(s > 0 for _, s, _ in frame.sealed)
    if c.work or c.open:
        counts["unfinished_prefixes"] += 1
    if any(j.paid for queue in c.work.values() for j in queue):
        counts["interrupted_copies"] += 1
    digest.update(repr((frame.t, frame.issued, frame.sealed, frame.loads,
                        frame.cost, frame.stored, frame.partial)).encode())
    if records is None:
        return
    for tag, q, amount, degree, _, _, ids in frame.issued:
        records[tag] = ((frame.t // q + 2) * q, degree - 1, frozenset(ids))
    for q, size, ids in frame.sealed:
        covered = set()
        for tag in ids:
            ss = records[tag][2]
            assert covered.isdisjoint(ss)
            covered.update(ss)
        assert size <= 18 * B * q
    stamps = {h.serial: c.files[h.file].stamp for h in c.heads.values()}
    for tag in list(records):
        end, _, ids = records[tag]
        if end <= frame.t + 1:
            assert all(stamps.get(j, tag) >= tag for j in ids)
            del records[tag]
            counts["deadlines"] += 1
    assert frame.published <= frame.virtual + sum(x[1] for x in records.values())


def trace(xs, B, counts, digest, *, exact=True, literal=False, deep=True):
    c = BucketLSM(B, audit=True)
    p = Phased(B, audit=True)
    expected = {}
    keys = {}
    records = {}
    ledger = Owners()
    history = []
    peak = Counter()
    total = 0
    opt = 0
    last = None
    for batch in xs:
        fresh = 0
        for key, value in batch:
            total += 1
            expected[key] = total, value
            fresh |= 1 << keys.setdefault(key, len(keys))
        step = c.tick(batch)
        pair = p.tick(batch)
        k = len(keys)
        audit(c, step, counts, records, deep, digest)
        counts["frames"] += 1
        assert pair.descriptors <= 2 * k and pair.rows <= 82 * k
        assert pair.moved <= 6 * B + 72 * B * max(1, (k // B).bit_length()) + 2
        assert p.total["base_rows"] <= p.total["steps"]
        if deep:
            assert all(c.get(key) == value == p.read(key) for key, value in expected.items())
            assert c.get(-1) == p.read(-1) == (0, None)
            ans = [(x, v) for x, (_, v) in sorted(expected.items()) if v is not None]
            assert c.scan() == p.scan() == ans
            assert c.scan(1, 4) == p.scan(1, 4) == [s for s in ans if 1 <= s[0] < 4]
        if exact:
            opt = ledger.advance((1 << k) - 1, fresh, int.bit_count)
            assert c.total["root"] <= 5 * opt and c.total["virtual"] <= opt
            assert c.total["cost"] <= 44 * opt
            assert p.total["cost"] <= 85 * opt
            counts["exact_prefixes"] += 1
            if literal and total <= 3:
                history.append(tuple(KV.delete(key, 1) if v is None
                                     else KV(key, 1, value=str(v)) for key, v in batch))
                assert resident_dp(history, block=lambda n: n)[0] == opt
                counts["arbitrary_cover_checks"] += 1
        for name, v in (("moves", step.moved), ("rows", step.stored + step.partial),
                        ("files", step.published), ("simultaneous_sizes", len(step.loads)),
                        ("phase_moves", pair.moved), ("phase_rows", pair.rows),
                        ("phase_files", pair.probes), ("phase_descriptors", pair.descriptors)):
            peak[name] = max(peak[name], v)
        if last is not None:
            assert last < step.t
        last = step.t
    assert all(c.get(key) == v == p.read(key) for key, v in expected.items())
    assert c.total["cost"] == (c.total["births"] + c.total["probes"] +
                                2 * (c.total["merge"] + c.total["cleanup"]))
    counts["traces"] += 1
    return dict(totals=dict(c.total), phases=dict(p.total), peaks=dict(peak),
                keys=len(expected), opt=opt if exact else None)

def random_batch(rng, k, B, t, probability=0.75):
    n = rng.randint(1, min(k, B)) if rng.random() < probability else 0
    return tuple((key, None if rng.randrange(5) == 0 else t * k + key)
                 for key in rng.sample(range(k), n))


def run():
    if not __debug__:
        raise RuntimeError("requires assertions")
    counts = Counter()
    digest = sha256()
    options = ((), ((0, 5),), ((0, None),), ((1, 4),), ((1, 2), (0, None)))
    for xs in product(options, repeat=4):
        trace(xs, 2, counts, digest, literal=True)
    rng = random.Random(393715)
    worst = (Fraction(0), None)
    for _ in range(275):
        k, B = rng.randint(1, 5), rng.randint(1, 5)
        xs = [random_batch(rng, k, B, t) for t in range(rng.randint(15, 45))]
        r = trace(xs, B, counts, digest, literal=True)
        ratio = Fraction(r["totals"]["cost"], r["opt"] or 1)
        if ratio > worst[0]:
            worst = ratio, dict(xs=[[list(e) for e in b] for b in xs], B=B, cost=r["totals"]["cost"], opt=r["opt"])
    runs = {}
    for k, B, n in ((6, 1, 256), (6, 3, 192), (23, 1, 3300), (55, 7, 1800),
                    (167, 5, 2500), (380, 1, 4600), (90, 16, 1300)):
        xs = [random_batch(rng, k, B, t) for t in range(n)]
        runs[f"refresh_{k}_{B}"] = trace(xs, B, counts, digest,
                                         exact=k <= 6, deep=k <= 55)
    for B in (1, 3, 12):
        xs = [tuple((k, k * 2) for k in range(i, i + B)) for i in range(0, 384, B)]
        xs += [()] * 1200
        xs += [((k, None),) for k in range(0, 384, 2)]
        xs += [((k, k),) for k in range(380, 0, -3)]
        xs += [((t % 7, None if t % 3 else 4),) for t in range(2000)]
        xs += [()] * 1200
        runs[f"freeze_{B}"] = trace(xs, B, counts, digest, exact=False, deep=False)
    # Ownership changes during a partially copied job and during cleanup.
    assert counts["canceled_gc"] and counts["published_gc"] and counts["discarded_copy_rows"]
    assert counts["interrupted_copies"] and counts["skipped_rows"]
    for klass in (BucketLSM, Phased):
        x = klass(2)
        for bad in (((1, 3), (1, 2)), ((1, 1), (2, 2), (3, None))):
            try:
                x.tick(bad)
            except ValueError:
                assert x.tick().cost == 0
            else:
                raise AssertionError("invalid batch accepted")
    return dict(counts=dict(counts), sha256=digest.hexdigest(),
                worst_random=worst[1], runs=runs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.save:
        LOG.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n",
                       encoding="utf8", newline="\n")
    else:
        assert result == json.loads(LOG.read_text("utf8"))
    print(result["counts"])
    print(result["sha256"])


if __name__ == "__main__":
    main()
