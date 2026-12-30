"""Cross-check exact owner DP and generate a prefix oracle for paged."""
import argparse
from fractions import Fraction
from itertools import product
import json
from math import ceil
from pathlib import Path
from random import Random
from types import SimpleNamespace

from .exact import family_dp, SearchLimit
from .intervals import interval_optimum
from .model import Decay, KV, frames, members, score
from .owners import Owners, headed, solve, unrounded
from .resident import resident_dp


def literal(xs, tariff):
    def mapped(f):
        return SimpleNamespace(universe=f.universe, batch=f.batch,
                               weight=lambda s: tariff(f.weight(s)))
    return family_dp(map(mapped, frames(xs)))[0]


def cases():
    yield ()
    yield (None, None)
    yield (KV("a", 3), KV("b", 1), KV.delete("a", 0), None, None)
    yield ((KV("a", 4), KV.delete("a", 0)), None, KV("b", 2))
    yield (Decay(6, ((3, 0),)), Decay(4, ((3, 1),)), None, 0)
    ops = (None, KV(0, 0), KV(0, Fraction(3, 2)), KV(1, 3, 3, 1), KV.delete(2, 1))
    for n in range(1, 4):
        yield from product(ops, repeat=n)


def traces(seed):
    rng = Random(seed)
    for _ in range(600):
        batches = []
        for _ in range(rng.randrange(1, 9)):
            batch = []
            for _ in range(rng.choices([0, 1, 2, 3], [2, 6, 2, 1])[0]):
                k = rng.randrange(5)
                w = Fraction(rng.randrange(17), rng.randrange(1, 6))
                b = rng.randrange(5)
                if b == 0:
                    x = KV.delete(k, w)
                elif b == 1:
                    x = KV(k, w, len(batches)+rng.randrange(1, 5), w/3)
                else:
                    x = KV(k, w)
                batch.append(x)
            batches.append(tuple(batch))
        yield tuple(batches)


def lanes(seed, length=1024):
    # Every lane is a cohort of whole pages. All its distinct keys are
    # overwritten together. See OWNERS.md for why grouping is exact here.
    weights = (1, 2, 3, 5, 8, 13)
    rng = Random(seed)
    masks = [1 << i for i in range(len(weights))]
    while len(masks) < length:
        i = len(masks)
        mode = (i // 64) % 4
        if mode == 0:
            mask = 0 if i % 5 == 0 else 1 << rng.randrange(6)
        elif mode == 1:
            mask = rng.randrange(64) if i % 3 else 0
        elif mode == 2:
            mask = 0 if i % 14 else 63
        else:
            mask = 1 << rng.randrange(2) if i % 7 else 1 << rng.randrange(6)
        masks.append(mask)
    dense, raw = Owners(ceil), Owners()
    current = 0
    def price(bits):
        return sum(weights[x.bit_length()-1] for x in members(bits))
    optimum = []
    for mask in masks:
        current |= mask
        a = dense.advance(current, mask, price)
        b = raw.advance(current, mask, price)
        assert a == b
        optimum.append(a)
    history = [tuple(KV(b.bit_length()-1, price(b)) for b in members(m)) for m in masks]
    witness = solve(history, headed)
    assert witness.prefixes == tuple(optimum)
    assert score(history, witness.covers).cost == optimum[-1]
    return dict(weights=weights, masks=masks, optimum=optimum), dict(
        queries=length, heads=len(weights), states=dense.states,
        projections=dense.projections, cohort_versions=sum(m.bit_count() for m in masks),
        physical_versions=sum(price(m)*64 for m in masks), optimum=optimum[-1])


def check(seed):
    c = dict(literal_full=0, literal_resident=0, interval=0, frames=0, states=0,
             projections=0, overlapping_witnesses=0)
    for xs in cases():
        for tariff in (unrounded, ceil, headed):
            r = solve(xs, tariff)
            assert r.cost == literal(xs, tariff)
            assert r.cost == resident_dp(xs, tariff)[0]
            c['literal_full'] += 1
            c['literal_resident'] += 1
    for xs in traces(seed):
        r = solve(xs)
        assert r.cost == score(xs, r.covers).cost == interval_optimum(xs, limit=None).cost
        c['interval'] += 1
        c['frames'] += len(xs)
        c['states'] += r.states
        c['projections'] += r.projections
        c['overlapping_witnesses'] += int(any(
            any(a & b for i, a in enumerate(cover) for b in cover[:i]) for cover in r.covers))
    try:
        solve([(0, 1, 2)], max_heads=2)
    except SearchLimit:
        pass
    else:
        raise AssertionError("limit was ignored")
    return c


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    seed = 43579
    tiny = check(seed)
    data, summary = lanes(seed+1)
    report = dict(seed=seed, checks=tiny, lanes=summary)
    print(json.dumps(report, indent=2))
    root = Path(__file__).resolve().parents[1]
    for file, value in [('paged/oracle.json', data), ('sim/logs/owners.json', report)]:
        path = root/file
        text = json.dumps(value, indent=2) + '\n'
        if args.save:
            path.write_text(text, encoding='utf8', newline='\n')
        else:
            assert path.read_text(encoding='utf8') == text, file


if __name__ == '__main__':
    main()
