"""Check both directions of STACK_TAGS.md on arbitrary finite price rows."""
import argparse
from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
from random import Random
import sys

from .audit import rewrite, weighted
from .check_prefix import histories
from .stack_tags import StackTags, adapt
from sim.exact import cover_dp
from sim.model import frames, score, union
from sim.setopt import evaluate, set_dp


def comparison(rows, path, states, batches, kappa, stats, eps=0, budgets=None):
    costs = [s[0] for s in states]
    nf, b, r, _, _ = rewrite(path, rows, costs, stats)
    owners = {}
    lifted = []
    born = rewritten = old_cost = 0
    for t, (frame, (prices, batch, live, fresh, erased)) in enumerate(zip(frames(batches), states)):
        if nf[t] is None:
            assert not live and not frame.universe
            lifted.append(())
            continue
        merged, active = nf[t]
        assert bool(merged) == bool(batch)
        if fresh:
            old = [x for x in live if x != fresh and x.first & merged]
            fee = sum(x.fee for x in old)
            assert all(x.duty & merged == x.duty for x in old)
            if budgets is not None:
                old_cost += rows[t][merged ^ batch]
                if old:
                    assert fee+erased <= max(budgets[t], kappa*(1+eps)*rows[t][merged ^ batch])
            elif old:
                assert fee+erased <= kappa*prices[merged ^ batch]
            born += fresh.fee
            rewritten += fee
            if not fresh.first & merged:
                assert not old
                stats["attached_to_survivor"] += 1
            dead = frame.universe ^ union(x.bit for x in live)
            new = dead | fresh.bit | union(x.bit for x in old)
            assert frame.weight(new) == fee+fresh.fee
            owners = {x.bit: new if new & x.bit else owners[x.bit] for x in live}
        files = tuple(sorted(set(owners.values())))
        for host, start in active:
            images = {owners[x.bit] for x in live if x.first & host}
            assert len(images) <= 1+(start < t)
            stats["extra_file"] += int(len(images) == 2)
        assert len(files) <= 2*len(active)-1 <= 2*len(path[t])-1
        lifted.append(files)

    witness = score(batches, lifted)
    assert witness.build == born+rewritten
    assert old_cost <= b
    assert budgets is None or sum(budgets) <= eps*b
    assert born <= kappa*b/(kappa-1) and rewritten <= (kappa*(1+eps)+eps)*b
    assert witness.read <= 2*r-sum(bool(p) for p in path)
    assert witness.build <= (kappa*(1+eps)+eps+kappa/(kappa-1))*b
    stats["comparison_paths" if budgets is None else "range_comparisons"] += 1


class RandomCover:
    """Unrelated LSM policy with long-lived, overlapping, superseded versions."""
    def __init__(self, rng):
        self.rng = rng
        self.kept = set()
        self.path = []

    def next_frame(self, f):
        self.kept = {x for x in sorted(self.kept) if self.rng.randrange(4)}
        if f.universe and self.rng.randrange(2):
            x = self.rng.randint(1, f.universe)
            self.kept.add(x)
        missing = f.universe ^ union(self.kept)
        if missing:
            self.kept.add(missing | self.rng.randint(0, f.universe))
        self.path.append(tuple(sorted(self.kept)))
        return self.path[-1]


def replay(rows, paths, kappa, rng, stats):
    alg = StackTags(kappa, check=False)
    states, batches = [], []
    for row in rows:
        previous = alg.removed
        batch = alg.advance(row)
        erased = alg.removed-previous
        states.append((alg.c, alg.batch, alg.live, alg.fresh, erased))
        batches.append(batch)
        assert not batch or (not batch[-1].deleted and
                             all(z.deleted and z.size == 0 for z in batch[:-1]))
        stats["popped"] += max(0, len(batch)-1)
        stats["frames"] += 1
    stats["cases"] += 1
    for path in paths:
        comparison(rows, path, states, batches, kappa, stats)
    for _ in range(2):
        source = RandomCover(rng)
        actual = evaluate(rows, adapt(rows, source, kappa, check=False))
        virtual = score(batches, source.path)
        assert actual.build <= virtual.build and actual.read <= virtual.read
        stats["online_paths"] += 1
    if len(rows[-1]) <= 8:
        real = set_dp(rows)
        comparison(rows, real.covers, states, batches, kappa, stats)
        stats["original_cover_dp"] += 1
        if alg.n <= 4:
            virtual = cover_dp(batches)
            assert real.cost <= virtual.cost <= (kappa+kappa/(kappa-1))*real.cost
            stats["both_optima"] += 1


def relay_paths(stats):
    # The scheduling scripts use sibling imports when run from their own folder.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"scheduling"))
    try:
        from relay import RelayLSM
    finally:
        sys.path.pop(0)
    for i, (rows, _) in enumerate(histories()):
        if i % 9 or i < 6:
            continue
        policy = RelayLSM()
        mapped = evaluate(rows, adapt(rows, policy, check=False))
        assert mapped.cost <= policy.virtual.writes+policy.virtual.reads
        stats["relay_runs"] += 1


def interval_trials(stats, rng):
    from sim.general import envelope
    from sim.model import members
    from sim.oracle12_audit import check_rows, deals
    from .interval_tags import IntervalTags
    from .stack_tags import Tag

    for i in range(408):
        rows = deals(rng, rng.randrange(1, 8), rng.randrange(2, 13), i % 3)
        check_rows(rows)
        eps = (Q(0), Q(1, 8), Q(1, 64), Q(1))[i % 4]
        tags = IntervalTags(eps)
        pieces, offsets, snapshots, batches, actual, budgets = [], [0], [], [], [], []
        source = RandomCover(rng)

        def expand(mask):
            return union(pieces[b.bit_length()-1] for b in members(mask))

        def events():
            for row in rows:
                end = len(row)-1
                batch = end ^ ((1 << offsets[-1])-1)
                if batch:
                    offsets.append(end.bit_length())
                    pieces.append(batch)
                def ask(a, b):
                    assert 0 <= a < b < len(offsets)
                    return row[(1 << offsets[b])-(1 << offsets[a])]
                before = tags.queries
                ops = tags.advance(bool(batch), ask)
                if not batch:
                    assert before == tags.queries
                live = tuple(Tag(x.bit, expand(x.duty), x.fee) for x in tags.live)
                fresh = live[-1] if batch else None
                budgets.append(tags.budget)
                if batch:
                    price = 0
                    old = end ^ batch
                    for x in reversed(live[:-1]):
                        price += x.fee
                        suffix = old & -x.first
                        assert price+tags.erased <= max(tags.budget,
                                                        2*(1+eps)*row[suffix])
                stats["range_deletions"] += max(0, len(ops)-1)
                stats["range_full_exception"] += int(bool(batch) and row[end] < row[batch])
                snapshots.append((envelope(row, check=False)[1], batch, live, fresh, tags.erased))
                batches.append(ops)
                yield ops

        for f in frames(events()):
            actual.append(tuple(expand(x) for x in tags.project(f, source.next_frame(f))))
        mapped, virtual = evaluate(rows, actual), score(batches, source.path)
        assert mapped.build <= virtual.build and mapped.read <= virtual.read
        path = [(len(row)-1,) if len(row) > 1 else () for row in rows]
        if len(rows[-1]) <= 8:
            path = set_dp(rows).covers
        comparison(rows, path, snapshots, batches, Q(2), stats, eps, budgets)
        stats["range_runs"] += 1
        stats["range_quotes"] += tags.queries

    for eps in (Q(1, 8), Q(1, 64)):
        tags = IntervalTags(eps)
        for i in range(1200):
            tags.advance(True, lambda a, b: b-a)
        assert len(tags.live) == 1200
        stats["long_series_queries_"+str(eps)] = tags.queries


def audit():
    stats, rng = Counter(), Random(73599)
    relay_paths(stats)
    for rows, paths in histories():
        replay(rows, paths, Q(2), rng, stats)
    # 1 and 2 merged under one host, then a suffix discount reaches into it.
    rows = weighted([100, 60, 5, 6])
    rows[2] = tuple(100*(m & 1)+5*bool(m & 2)+5*bool(m & 4) for m in range(8))
    rows[3] = tuple(rows[2][m & 7]+6*bool(m & 8) for m in range(16))
    for kappa in (Q(3, 2), Q(2), Q(3)):
        replay(rows, [[(1,), (3,), (3, 4), (3, 12)]], kappa, rng, stats)
    assert all(stats[k] for k in ("extra_file", "attached_to_survivor", "popped", "both_optima"))
    interval_trials(stats, rng)
    return dict(stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("stack_tags.json")
    if parser.parse_args().save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
