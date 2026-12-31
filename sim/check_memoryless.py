"""Exact branch audit. No Monte Carlo estimates of the competitive ratio."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import lcm
from pathlib import Path
import random

from .exact import cover_dp, optimum
from .memoryless import Row, mass, step, transitions
from .model import frames, members, score


LOG = Path(__file__).with_name("logs") / "memoryless.json"


def arbitrary(xs, k, rng):
    """Occasionally retire, duplicate, revive or partially transfer records."""
    last = ()
    path = []
    for f in frames(xs):
        if not f.universe:
            path.append(())
            continue
        groups = list(last)[:rng.randrange(min(k - 1, len(last)) + 1)]
        groups += [0] * rng.randint(1, k - len(groups))
        for flag in members(f.universe):
            at = rng.randrange(len(groups))
            groups[at] |= flag
            if rng.random() < 0.3:
                groups[rng.randrange(len(groups))] |= flag
        last = tuple(sorted(set(groups) - {0}))
        path.append(last)
    return score(xs, path, k)


def audit(xs, k, compare, stats, stream, sample=False):
    weights, arrival = {}, {}
    states = {frozenset(): F(1)}
    started = {}
    actual = F(0)
    cost = F(0)
    worst = (F(0), 0)
    for f, opt in zip(frames(xs), compare.covers, strict=True):
        t = f.t
        older = started
        started = {u: older.get(u, t) for u in opt}
        born = sum(f.weight(u) for u in opt if u not in older)
        cost += born
        q = f.weight(f.batch)
        batch = []
        for flag in members(f.batch):
            # Scramble order deliberately. Identities are never used to sort.
            name = (flag.bit_length() * 37039 + 7341) % 1000003
            weights[name], arrival[name] = flag, t
            batch.append(Row(name, f.weight(flag)))
        fresh = frozenset(batch)
        following = defaultdict(F)
        for cover, probability in states.items():
            stats["states"] += 1
            options = transitions(k, cover, fresh)
            assert sum(z.chance for z in options) == 1
            sorted_old = sorted(cover, key=mass, reverse=True)
            def epoch(run):
                return max(arrival[y.identity] for y in run)
            def rank(runs):
                return sum(i * mass(run) for i, run in enumerate(runs))
            def balance(cols, runs):
                return sum(item.weight for run in runs for item in run
                           for mask, birth in cols.items()
                           if mask & weights[item.identity] and epoch(run) < birth)
            assert all(epoch(a) < min(arrival[x.identity] for x in b)
                       for a, b in zip(sorted_old, sorted_old[1:]))
            prev = balance(older, sorted_old)
            available = balance(started, sorted_old)
            assert available <= prev + born - q
            mean_pivot = mean_back = mean_fwd = mean_total = F(0)
            normal = F(0)
            if f.batch and len(cover) == k and all(map(mass, cover)):
                normal = 1 / sum(1 / mass(u) for u in cover)
            forward = Counter()
            for z in options:
                stats["branches"] += 1
                stats["forced_absorptions"] += z.forced
                stats["zero_pivots"] += int(z.pivot is not None and mass(z.pivot) == 0)
                dist = z.chance
                next_cover = z.cover
                out = sorted(next_cover, key=mass, reverse=True)
                assert len(out) <= k and len(set(map(mass, out))) == len(out)
                assert sum(map(len, out)) == len(weights)
                assert {v.identity for s in out for v in s} == weights.keys()
                assert sum(mass(u) for u in next_cover - cover) == z.charge
                assert not f.batch or len(next_cover - cover) == 1
                assert all(epoch(a) < min(arrival[x.identity] for x in b)
                           for a, b in zip(out, out[1:]))
                assert all(x in cover for x in out[:-1])
                pivot = z.pivot
                fee = mass(pivot) if pivot is not None else F(0)
                assert fee * dist == normal
                assert z.charge + rank(out) <= k*q + rank(sorted_old) + fee
                back = F(0)
                if pivot is not None:
                    assert pivot not in out
                    for row in pivot:
                        mask = min(u for u in opt if weights[row.identity] & u)
                        if epoch(pivot) < started[mask]:
                            back += row.weight
                        else:
                            assert started[mask] < t
                            forward[mask] += dist * row.weight
                after = balance(started, out)
                assert after + back <= available
                mean_pivot += dist * fee
                mean_back += dist * back
                mean_fwd += dist * (fee - back)
                mean_total += dist * (z.charge + rank(out) + k * after)
                actual += probability * dist * z.charge
                following[next_cover] += probability * dist
            assert mean_pivot == k * normal == mean_back + mean_fwd
            assert all(w <= normal for w in forward.values())
            assert mean_fwd <= (k - 1)*normal
            assert normal <= mean_back
            assert mean_total <= k * born + rank(sorted_old) + k * prev
            if sample:
                d = lcm(*(z.chance.denominator for z in options))
                off = 0
                for z in options:
                    end = off + int(z.chance*d)
                    for point in (off, end-1):
                        assert step(k, cover, fresh, random_below=lambda n: point) == z.cover
                        stats["sampler_endpoints"] += 1
                    off = end
                assert off == d
        states = dict(following)
        assert sum(states.values()) == 1
        assert actual <= k*cost
        stream.update(f"{k},{t},{actual},{cost},{len(states)}\n".encode())
        stats["prefixes"] += 1
        if cost and actual/cost > worst[0]:
            worst = actual/cost, t
    assert cost == compare.cost
    stats["comparisons"] += 1
    return actual, worst

def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    stats = Counter()
    stream = sha256()
    peaks = {}
    rng = random.Random(887613)
    for k in range(1, 6):
        best = F(0)
        witness = None
        for seq in product((None, 0, 1, 3), repeat=5):
            cmp = optimum(seq, k)
            if sum(1 for x in seq if x is not None) <= 3:
                assert cover_dp(seq, k).cost == cmp.cost
                stats["direct_optima"] += 1
            val, _ = audit(seq, k, cmp, stats, stream)
            if cmp.cost and val/cmp.cost > best:
                best, witness = val/cmp.cost, seq
        for _ in range(52):
            n = rng.randint(5, 14)
            alphabet = (None, 0, F(1, 3), 1, 2, 7, F(1, 23), (2, 5), (0, 0))
            xs = tuple(rng.choice(alphabet) for _ in range(n))
            cmp = optimum(xs, k)
            val, _ = audit(xs, k, cmp, stats, stream)
            if cmp.cost and val/cmp.cost > best:
                best, witness = val/cmp.cost, xs
            audit(xs, k, arbitrary(xs, k, rng), stats, stream, sample=True)
        peaks[str(k)] = dict(ratio=str(best), trace=repr(witness))
    tails = []
    for k in range(2, 6):
        xs = tuple(1 << (k-i) for i in range(k)) + (0,) * 18
        opt = optimum(xs, k)
        val, _ = audit(xs, k, opt, stats, stream)
        tails.append(dict(k=k, expected=str(val), opt=opt.cost))
    return dict(counts=dict(stats), worst_complete_examples=peaks, tails=tails,
                prefix_digest=stream.hexdigest())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.save:
        LOG.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n",
                       encoding="utf8", newline="\n")
    else:
        assert result == json.loads(LOG.read_text("utf8"))
    print(result["counts"], result["prefix_digest"])


if __name__ == "__main__":
    main()
