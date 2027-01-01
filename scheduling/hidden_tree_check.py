"""Integer certificates and small path audits for the hidden tree bound."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import json


def parameters(height, k, F, det=False):
    """Parameters need not expand the records, tree, or wait frames."""
    if height < 1 or min(k, F) < 2:
        raise ValueError("positive height, k,F >=2")
    degrees = []
    held = 2
    count = width = 1
    for _ in range(height):
        degree = F * held
        held += degree
        degrees.append(degree)
        width *= degree
        count += width
    L = F * count * (count + 1)
    root = L * width
    missed = Q(1) if det else 1 - Q(1, k)
    lower = (height + 1 + height * missed) * root
    upper = (height + 1) * (1 + Q(1, F)) * root
    assert prod(degrees) * L == root
    assert count * (count + 1) == Q(root, F * width)
    return dict(
        height=height,
        k=k,
        F=F,
        deterministic=det,
        ratio=str(lower / upper),
        nodes_bits=count.bit_length(),
        leaf_bits=L.bit_length(),
        root_bits=root.bit_length(),
    )


def union(files):
    a = 0
    for f in files:
        a |= f
    return a


def atoms(f):
    while f:
        yield f & -f
        f &= f - 1


@dataclass(frozen=True)
class Node:
    batch: int
    weight: int
    start: int
    end: int
    kids: tuple
    hidden: tuple


@dataclass(frozen=True)
class Frame:
    born: int
    U: int
    independent: tuple
    group: int
    weight: int
    kids: tuple
    hidden: tuple

    def pieces(self, file):
        # Split the actual price into the independent and current group
        # summands. This representation also checks no unit is billed twice.
        out = {b: v for b, v in self.independent if file & b}
        if self.group:
            touch = file & self.group
            if touch:
                out[self.group] = self.weight
            if not (touch and self.hidden):
                for i, (batch, v) in enumerate(self.kids):
                    mask = self.hidden[i] if self.hidden else batch
                    if (mask & file).bit_count() > int(bool(touch)):
                        out[batch] = v
        return out

    def quote(self, file):
        return sum(self.pieces(file).values())


class Instance:
    def __init__(self, levels, k, L, rng, targets=None):
        self.levels = tuple(levels)
        self.k = k
        self.L = L
        self.rng = rng
        self.targets = iter(targets) if targets is not None else None
        self.nodes = []
        self.frames = []
        self.birth = []
        self.live = {}
        self.U = 0
        self.root = self.visit(len(levels))

    def frame(self, count, b=0, w=0, kids=(), hidden=()):
        new = ((1 << count) - 1) << (self.U.bit_length())
        self.U |= new
        self.birth.extend([len(self.frames)] * count)
        pairs = tuple((c.batch, c.weight) for c in kids)
        self.frames.append(Frame(new, self.U, tuple(self.live.items()), b, w, pairs, hidden))

    def visit(self, j):
        kids = tuple(self.visit(j - 1) for _ in range(self.levels[j - 1])) if j else ()
        a = kids[0].weight if kids else 0
        w = a * len(kids) if kids else self.L
        for child in kids:
            assert self.live.pop(child.batch) == a
        b = ((1 << self.k) - 1) << self.U.bit_length()
        t = len(self.frames)
        self.frame(self.k, b, w, kids)
        hidden = tuple(
            list(atoms(c.batch))[
                self.rng.randrange(self.k) if self.targets is None else next(self.targets)
            ]
            for c in kids
        )
        for r in range(a):
            self.frame(int(r == 0), b, w, kids, hidden)
        self.live[b] = w
        v = Node(b, w, t, len(self.frames) - 1, kids, hidden)
        self.nodes.append(v)
        return v

    def static(self, file):
        return self.frames[self.birth[file.bit_length() - 1]].quote(file) if file else 0


def offline(tree, c):
    current = {}
    archive = 0
    price = read = 0
    last = set()
    visits = {v.start: v for v in tree.nodes}
    for t, frame in enumerate(tree.frames):
        if t in visits:
            v = visits[t]
            current[v.batch] = v.batch | union(v.hidden)
        elif frame.born:
            for child, _ in frame.kids:
                del current[child]
            active = frame.group | union(frame.hidden) | union(b for b, _ in frame.independent)
            archive = frame.U ^ active
            assert frame.quote(archive) == 0
        out = set(current.values())
        if archive:
            out.add(archive)
        assert union(out) == frame.U
        assert all(frame.quote(f) == tree.static(f) for f in out - last)
        price += sum(frame.quote(f) for f in out - last)
        read += len(out)
        last = out
        c["offline_frames"] += 1
    assert price == tree.root.weight * (1 + len(tree.levels))
    return price + read


def trial(tree, kind, rng):
    last = set()
    path = []
    for t, row in enumerate(tree.frames):
        out = set(last)
        if kind == "split":
            if row.born:
                out.add(row.born)
        elif kind == "upgrade":
            if row.born:
                out.add(row.born | (0 if row.hidden else union(b for b, _ in row.kids)))
        elif kind == "between":
            if row.born:
                out.add(row.born | union(b for b, _ in row.independent))
        elif kind == "separate":
            if row.born:
                out.add(row.born)
                if row.kids and not row.hidden:
                    out.add(union(b for b, _ in row.kids))
        elif kind == "after":
            if row.born:
                out.add(row.born | union(row.hidden))
        elif kind == "guess":
            if row.born:
                out.add(row.born | union(b & -b for b, _ in row.kids))
        elif kind == "full":
            if row.born:
                out = {row.U}
        elif kind == "repair":
            if row.born and not row.hidden:
                out.add(row.born | union(b & -b for b, _ in row.kids))
            if row.hidden and row.born:
                grab = row.born | row.group | union(row.hidden)
                out.add(grab)
        else:
            out = {f for f in last if rng.random() < 0.68}
            must = row.U ^ union(out)
            if must:
                m = must & rng.randint(0, row.U)
                if m:
                    out.add(m | rng.randint(0, row.U))
                if must ^ m:
                    out.add((must ^ m) | rng.randint(0, row.U))
            if rng.random() < 0.5:
                out.add(rng.randint(1, row.U))
        assert union(out) == row.U and 0 not in out
        last = out
        path.append(out)
    return path


def audit(tree, path, c):
    fresh = []
    prev = set()
    tickets = {}
    reads = set()
    dynamic = static = 0
    for t, (row, shown) in enumerate(zip(tree.frames, path, strict=True)):
        extra = shown - prev
        fresh.append(extra)
        for f in extra:
            cap = tree.static(f)
            assert row.quote(f) <= cap
            dynamic += row.quote(f)
            static += cap
            for b, v in row.pieces(f).items():
                tickets[t, f, b] = v
        reads.update((t, f) for f in shown)
        dynamic += len(shown)
        static += len(shown)
        prev = shown
        c["online_frames"] += 1
    paid = hits = 0

    def bill(t, f, group, amount):
        nonlocal paid
        assert tickets.pop((t, f, group)) == amount
        paid += amount

    for v in tree.nodes:
        t, b, w = v.start, v.batch, v.weight
        sources = [f for f in fresh[t] if f & b]
        assert sources
        G = sources[0]
        bill(t, G, b, w)
        if not v.kids:
            continue
        a = v.kids[0].weight
        if len(sources) > 1:
            bill(t, sources[1], b, w)
            c["duplicate_parent"] += 1
            continue
        good = tuple(
            (G & child.batch).bit_count() <= 1 and bool(target & G)
            for child, target in zip(v.kids, v.hidden, strict=True)
        )
        hits += a * sum(good)
        second = next(
            ((s, f) for s in range(t + 1, v.end + 1) for f in fresh[s] if f & b), None
        )
        if second:
            bill(*second, b, w)
            c["late_parent"] += 1
            continue
        for child, tar, hit in zip(v.kids, v.hidden, good, strict=True):
            u = child.batch
            if (G & u).bit_count() >= 2:
                bill(t, G, u, a)
                c["upgrade"] += 1
                continue
            if hit:
                c["single_hit"] += 1
                continue
            old = next(
                ((s, f) for s in range(child.end + 1, t) for f in fresh[s] if f & u), None
            )
            if old:
                bill(*old, u, a)
                c["between_subtrees"] += 1
                continue
            solo = next((f for f in fresh[t] if not f & b and f & u), None)
            if solo:
                bill(t, solo, u, a)
                c["separate_on_arrival"] += 1
                continue
            late = next(
                (
                    (s, f)
                    for s in range(t + 1, v.end + 1)
                    for f in fresh[s]
                    if not f & b and f & tar
                ),
                None,
            )
            if late:
                bill(*late, u, a)
                c["separate_after_reveal"] += 1
                continue
            for s in range(t + 1, v.end + 1):
                f = next(f for f in path[s] if f & tar)
                assert all(f in path[r] for r in range(child.end, s + 1))
                reads.remove((s, f))
                paid += 1
                c["individual_reads"] += 1
    assert paid + sum(tickets.values()) + len(reads) == dynamic
    assert static >= dynamic >= paid >= (2 * len(tree.levels) + 1) * tree.root.weight - hits
    c["online_paths"] += 1
    return dynamic, static


def table_laws(c, rng):
    # Two children, two records each, two parent records and one marker.
    for targets in product(range(2), repeat=2):
        tree = Instance([2], 2, 2, rng, targets)
        before = []
        for row in tree.frames:
            dyn = [row.quote(f) for f in range(row.U + 1)]
            permanent = [tree.static(f) for f in range(row.U + 1)]
            assert all(y >= dyn[i] for i, y in enumerate(before))
            for f in range(row.U + 1):
                assert dyn[f] <= permanent[f]
                for prior in tree.frames:
                    if prior.U > row.U:
                        break
                    assert permanent[f & ~prior.U] <= permanent[f]
                    c["static_suffix"] += 1
                for g in range(row.U + 1):
                    assert max(dyn[f], dyn[g]) <= dyn[f | g] <= dyn[f] + dyn[g]
                    assert permanent[f | g] <= permanent[f] + permanent[g]
                    c["price_pairs"] += 1
            before = dyn


def run():
    rng = Random(700219)
    c = Counter()
    table_laws(c, rng)
    for degrees, k, L in [
        ([2], 2, 3),
        ([3, 2], 2, 2),
        ([2, 2, 2], 3, 2),
        ([5, 3, 2], 4, 1),
        ([2, 3], 4, 4),
    ]:
        for _ in range(8):
            tree = Instance(degrees, k, L, rng)
            offline(tree, c)
            for kind in (
                "split",
                "guess",
                "full",
                "repair",
                "mixed",
                "upgrade",
                "between",
                "separate",
                "after",
            ):
                audit(tree, trial(tree, kind, rng), c)
    assert all(
        c[name] > 0
        for name in (
            "duplicate_parent",
            "late_parent",
            "upgrade",
            "single_hit",
            "between_subtrees",
            "separate_on_arrival",
            "separate_after_reveal",
            "individual_reads",
        )
    )
    # Average over all targets on a two-level tree, using fixed strategies.
    totals = Counter()
    for choices in product(range(2), repeat=6):
        tree = Instance([2, 2], 2, 3, rng, choices)
        for kind in ("guess", "split", "repair", "full"):
            totals[kind] += audit(tree, trial(tree, kind, rng), c)[0]
        c["finite_inputs"] += 1
    assert min(totals.values()) >= 64 * tree.root.weight * (3 + 2 * Q(1, 2))
    # small explicit example with actual prescribed fanout and times
    tree = Instance([4], 4, 60, rng)
    off = offline(tree, c)
    assert off <= 2 * Q(3, 2) * tree.root.weight
    # h=2, F=2 gives n1=12, n2=4, N=53. Read cost is affine in L.
    for F, h in [(2, 2), (3, 2), (2, 3), (4, 2)]:
        degrees = [2 * F * (F + 1) ** i for i in reversed(range(h))]
        tree = Instance(degrees, 2, 1, rng)
        N = len(tree.nodes)
        Z = tree.root.weight
        read = offline(tree, c) - (h + 1) * Z
        births = sum(1 for f in tree.frames if f.born and not f.hidden)
        assert births == N
        assert read <= N * (N + 1) + Q(h * Z, F)
    certs = [
        parameters(*p)
        for p in [
            (4, 10, 20),
            (10, 20, 80),
            (25, 50, 100),
            (64, 128, 256),
            (250, 500, 1000),
            (10, 2, 80, True),
        ]
    ]
    return {"checks": dict(c), "certificates": certs}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == data
