"""Exact bounds, small schedules and physical charge audits for the LSM tree."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import json

SCALE = 10**28


def interval(K, m):
    """Integer outward rounding after each multiplication."""
    base = (K - 1) * SCALE
    lo, hi = base // K, -(-base // K)
    a = b = SCALE
    while m:
        if m & 1:
            a, b = a * lo // SCALE, -(-b * hi // SCALE)
        lo, hi = lo * lo // SCALE, -(-hi * hi // SCALE)
        m >>= 1
    return Q(a, SCALE), Q(b, SCALE)


def cert(K, m, h, F, target):
    assert 1 <= m < K and h >= 1 and F >= 2
    c = Q(m, K)
    lo, hi = interval(K, m)
    assert 0 < lo <= hi < 1
    x = sum(lo**i for i in range(h))
    y = sum(hi**i for i in range(h))
    lower = (1 + x - Q(1, F)) / (1 + Q(1, F) + (1 - c * lo + Q(2, F)) * y)
    assert lower > Q(target)
    B = 1
    degrees = []
    for _ in range(h):
        degrees.append(B * F)
        B += degrees[-1]
    N = F * h * h * prod(degrees)
    L = ((3 * F * B + K - 1) // K) * K
    assert L % K == 0 and L >= 3 * F * B
    return dict(
        K=K,
        m=m,
        height=h,
        F=F,
        target=target,
        q_floor=lo * SCALE // 1,
        q_ceil=hi * SCALE // 1,
        bound_floor=lower * SCALE // 1,
        inserts_bits=N.bit_length(),
        weight_bits=L.bit_length(),
    )


def distribution(K, m):
    p = 1 - Q(1, K)
    outcomes = [(i, p ** (i - 1) / K) for i in range(1, m + 1)] + [(m + K, p**m)]
    assert sum(r for _, r in outcomes) == 1
    return outcomes


def local_tests(c):
    for K in range(2, 17):
        for m in range(1, K):
            outcomes = distribution(K, m)
            q = outcomes[-1][1]
            lo, hi = interval(K, m)
            assert lo <= q <= hi
            for d in [1, 3, 7]:
                a = K * d
                costs = [(u * d, p) for u, p in outcomes]
                offline = sum(min(u, a) * p for u, p in costs)
                assert offline == a * (1 - Q(m, K) * q)
                for t in range((m + K) * d + 1):
                    # Purchase after t rented frames if that frame exists.
                    cost = sum((u if u <= t else t + a) * p for u, p in costs)
                    assert cost >= a
                    c["local_policies"] += 1


def union(items):
    s = 0
    for item in items:
        s |= item
    return s


def bits(s):
    while s:
        yield s & -s
        s &= s - 1


@dataclass(frozen=True)
class Group:
    heads: int
    born: int
    end: int
    file: int


class Trace:
    """Bit 2i represents a positive version, 2i+1 its zero successor."""

    def __init__(self, N, degrees, K, m, L, outcomes, singles):
        self.pos = sum(1 << (2 * i) for i in range(N))
        self.L = L
        self.U = 0
        self.frames = []
        self.trials = []
        self.snap = set()
        self.off = self.core = 0
        self.weight = Q(1)
        assert L % K == 0
        rows = [[] for _ in degrees]
        pending = 0
        choices = iter(outcomes)
        for i in range(N):
            files = {g.file for row in rows for g in row}
            gone = ((pending & self.pos) & ~(pending >> 1)) << 1
            archived = 0
            if singles and gone:
                retain = set(self.snap)
                for atom in bits(gone):
                    archived |= atom
                    self.frame(
                        atom,
                        files
                        | {archived | (pending if archived == gone else 0)}
                        | (retain if archived != gone else set()),
                        0,
                    )
                gone = 0
            atom = 1 << (2 * i)
            new = atom | pending | archived | gone
            birth = len(self.frames)
            self.frame(atom | gone, files | {new}, L)
            self.core += L
            g = Group(atom, birth, birth, new)
            pending = 0
            for j, n in enumerate(degrees):
                rows[j].append(g)
                if len(rows[j]) < n:
                    break
                kids = rows[j]
                rows[j] = []
                assert not any(rows[: j + 1])
                a = L * prod(degrees[:j])
                assert all(v.heads.bit_count() * L == a for v in kids)
                assert all(u.end < v.born for u, v in zip(kids, kids[1:]))
                u, r = next(choices)
                self.weight *= r
                long = u > m
                size = u * (a // K)
                held = {g.file for row in rows for g in row}
                combined = union(v.file for v in kids)
                use = {combined} if long else {v.file for v in kids}
                t = len(self.frames)
                for s in range(size):
                    self.frame(0, held | use, n * a if long and not s else 0)
                self.trials.append((j, t, len(self.frames), kids, a))
                self.core += n * (a if long else size)
                if j + 1 == len(rows) or not long:
                    pending = combined
                    break
                g = Group(
                    union(v.heads for v in kids), kids[0].born, len(self.frames) - 1, combined
                )

    def paid(self, f):
        return f & self.pos & ~(f >> 1)

    def frame(self, born, files, expected):
        assert not self.U & born
        self.U |= born
        assert union(files) == self.U
        write = sum(self.paid(f).bit_count() * self.L for f in files - self.snap)
        assert write == expected
        self.off += write + len(files)
        self.frames.append((born, self.U))
        self.snap = files


def audit(tr, kind, c, rng):
    prev = set()
    path = []
    reads = set()
    fees = set()
    cost = 0
    for t, (born, U) in enumerate(tr.frames):
        out = set(prev)
        if kind == "single":
            out.update(bits(born))
        elif kind == "full":
            out = {U}
        elif kind == "alternate":
            if born:
                out.add(born)
            elif t % 3 == 1:
                out = {U}
        else:
            out = {f for f in prev if rng.randrange(3)}
            if rng.randrange(2):
                out.add(rng.randint(1, U) & U or U)
            missing = U ^ union(out)
            if missing:
                out.add(missing | (rng.randint(0, U) & U))
        assert 0 not in out and union(out) == U
        for f in out - prev:
            for bit in bits(tr.paid(f)):
                cost += tr.L
                fees.add((t, f, bit))
        reads.update((t, f) for f in out)
        cost += len(out)
        path.append(out)
        prev = out
    charged = 0
    for t, (born, _) in enumerate(tr.frames):
        for bit in bits(born & tr.pos):
            fees.remove((t, next(f for f in path[t] if bit & f), bit))
            charged += tr.L
    for j, t, end, kids, a in tr.trials:
        for g in kids:
            missing = g.heads
            records = []
            for s in range(g.end + 1, end):
                for f in path[s] - path[s - 1]:
                    assert not (missing << 1) & tr.frames[s][1]
                    for bit in bits(missing & f):
                        records.append((s, f, bit))
                        missing ^= bit
                if not missing:
                    assert len(records) * tr.L == a
                    for entry in records:
                        fees.remove(entry)
                    charged += a
                    c["advance" if s < t else "buy"] += 1
                    break
                if s >= t:
                    bit = missing & -missing
                    f = next(f for f in path[s] if bit & f)
                    assert all(f in path[y] for y in range(g.end, s + 1))
                    reads.remove((s, f))
                    charged += 1
                    c["rents"] += 1
                    if records:
                        c["partial_rents"] += 1
    assert charged + len(fees) * tr.L + len(reads) == cost
    c["paths"] += 1
    return charged


def small(c):
    rng = Random(48601)
    for N, ds, K, m, L in [(8, [2, 2], 2, 1, 2), (6, [2, 2], 3, 2, 3), (8, [2, 2, 2], 2, 1, 4)]:
        limit = sum(N // prod(ds[: j + 1]) for j in range(len(ds)))
        outcomes = distribution(K, m)
        q = outcomes[-1][1]
        # Variable-length paths use each random choice only when a test starts.
        totals = Counter()
        seen = set()
        prob = Q(0)
        masses = [Q(0)] * len(ds)
        for draws in product(outcomes, repeat=limit):
            if any(draws[:n] in seen for n in range(limit + 1)):
                continue
            for single in [False, True]:
                tr = Trace(N, ds, K, m, L, draws, single)
                assert tr.off >= tr.core
                if single:
                    assert all(b.bit_count() <= 1 for b, _ in tr.frames)
                else:
                    assert all(not b or (b & tr.pos).bit_count() == 1 for b, _ in tr.frames)
                c["traces"] += 1
                c["offline_frames"] += len(tr.frames)
                for kind in ("single", "full", "alternate", "overlap"):
                    paid = audit(tr, kind, c, rng)
                    if kind != "overlap":
                        key = (kind, single)
                        totals[key] += tr.weight * paid
            seen.add(draws[: len(tr.trials)])
            prob += tr.weight
            totals["off"] += tr.weight * tr.core
            for j, _, _, kids, a in tr.trials:
                masses[j] += tr.weight * len(kids) * a
        assert prob == 1 and masses[0] == N * L
        for j in range(1, len(ds)):
            assert 0 <= q * masses[j - 1] - masses[j] < L * prod(ds[: j + 1])
        assert totals.pop("off") == N * L + (1 - Q(m, K) * q) * sum(masses)
        assert min(totals.values()) >= N * L + sum(masses)
        c["outcomes"] += len(seen)


def run():
    c = Counter()
    local_tests(c)
    small(c)
    assert all(c[k] for k in ("rents", "advance", "buy", "partial_rents"))
    tests = [
        cert(*p)
        for p in [
            (100, 77, 6, 1000, "1.295"),
            (1000, 768, 12, 10000, "1.3014"),
            (100000, 76804, 15, 100000, "1.30198"),
            (1000000, 768039, 20, 10000000, "1.3020165"),
            (1000000000, 768039000, 32, 1000000000, "1.30201713"),
        ]
    ]
    return dict(scale=SCALE, checks=dict(c), certificates=tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    data = run()
    print(json.dumps(data, indent=2))
    assert json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8")) == data
