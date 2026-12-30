"""Independent certificate utilities. All calculations use exact rationals."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable

from .model import Batch, Cover, Decay, KV, Number, amount, frames, members, unpack, validate


@dataclass(frozen=True, slots=True)
class DualCheck:
    feasible: bool
    value: Number
    max_violation: Number
    interval: tuple[int, int] | None
    offending_mask: int


def verify_dual(xs: Iterable[Batch], rows: Iterable[Iterable[Number]]) -> DualCheck:
    """Min-Sum interval-cover dual in the additive / global-decrease model.

    rows[t-1][i] is the charge assigned to version i at t, for all 0 ≤ i < |U_t|.
    With KV records this certifies the LSM optimum through weak duality.
    """
    fs = list(frames(xs))
    y = [tuple(amount(z) for z in row) for row in rows]
    if len(y) != len(fs) or any(len(y[i]) != len(f.sizes) for i, f in enumerate(fs)):
        raise ValueError("expected one dual coordinate per revealed version and time")
    violation, interval, mask = 0, None, 0
    for i, f in enumerate(fs):
        h = [-f.global_weight(1 << x) for x in range(len(f.sizes))]
        for j in range(i, len(fs)):
            excess = -(j - i + 1)
            for x in range(len(h)):
                h[x] += y[j][x]
                if h[x] > 0:
                    excess += h[x]
            if excess > violation:
                violation, interval = excess, (i + 1, j + 1)
                mask = sum(1 << x for x, d in enumerate(h) if d > 0)
    return DualCheck(violation == 0, sum(map(sum, y)), violation, interval, mask)


def global_instance(xs: Iterable[Batch]) -> tuple:
    """Offline diagnostic only: materialize the global-decreasing input §3.3."""
    xs = tuple(xs)
    fs = list(frames(xs))
    result = []
    for i, f in enumerate(fs):
        parsed = []
        for b in members(f.batch):
            current = start = f.global_weight(b)
            drops = []
            for g in fs[i + 1:]:
                new = g.global_weight(b)
                if current != new:
                    drops.append((g.t, new))
                    current = new
            parsed.append(Decay(start, tuple(drops)))
        result.append(tuple(parsed))
    return tuple(result)


def verify_kv_reads(xs: Iterable[Batch], covers: Iterable[Cover]) -> int:
    """Simulate component-local GC and Get for every key at every step.

    Physical payloads are represented by their ordinal version IDs. An expired
    or deleted newest version suppresses *all* older values. No read uses a
    component that has been deleted. Returns the number of checked key queries.
    """
    versions: list[KV] = []
    latest: dict[str | int, int] = {}
    active: dict[int, dict[str | int, int]] = {}
    checks = 0
    for t, (batch, cover) in enumerate(zip(xs, covers, strict=True), 1):
        for x in unpack(batch):
            if not isinstance(x, KV):
                raise TypeError("read verification expects KV records only")
            latest[x.key] = len(versions)
            versions.append(x)
        cover = validate(cover, (1 << len(versions)) - 1)
        next_active = {}
        for s in cover:
            if s in active:
                next_active[s] = active[s]
                continue
            contents = {}
            for b in members(s):
                v = b.bit_length() - 1
                contents[versions[v].key] = v
            next_active[s] = contents
        active = next_active
        for key, reference in latest.items():
            actual = max(c.get(key, -1) for c in active.values())
            if actual != reference:
                raise AssertionError((key, t, actual, reference))
            newest = versions[actual]
            answer = newest.value if newest.visible(t) else None
            ref = versions[reference]
            expected = None if ref.deleted or (ref.expires is not None and t >= ref.expires) else ref.value
            if answer != expected:
                raise AssertionError((key, t, answer, expected))
            checks += 1
    return checks
