"""Incremental current-head store. See research/BUCKETS.md for the cost model.

Keys and pointers are resident metadata. Values are fetched by row address.
A row is one transfer unit, not an entire disk run. This is an executable
cost-model implementation, not a durable database or a cache simulation.
"""
from __future__ import annotations

from bisect import bisect_left
from collections import Counter, OrderedDict, deque
from dataclasses import dataclass, field
from itertools import accumulate
from typing import Iterable

from .incremental import power
from .scalar import Handle, Scalar


@dataclass(slots=True)
class File:
    stamp: int
    slots: dict[int, tuple[int, int | None]]
    owners: set[int]


@dataclass(slots=True)
class Head:
    serial: int
    handle: Handle
    slot: int
    file: int


@dataclass(slots=True)
class Copy:
    stamp: int
    keys: deque[tuple[int, int]]
    scratch: dict[int, tuple[int, int | None]] = field(default_factory=dict)
    paid: int = 0


@dataclass(slots=True)
class Frame:
    t: int
    births: int
    virtual: int = 0
    published: int = 0
    # Audit records describe operations without retaining old payloads.
    issued: list[tuple] = field(default_factory=list)
    sealed: list[tuple] = field(default_factory=list)
    loads: dict[int, int] = field(default_factory=dict)
    changes: Counter = field(default_factory=Counter)
    root_mass: int = 0
    stored: int = 0
    partial: int = 0
    cleanup: int = 0

    @property
    def copies(self):
        return sum(self.loads.values()) + self.cleanup

    @property
    def moved(self):
        return self.births + 2 * self.copies

    @property
    def cost(self):
        return self.published + self.moved


def nominal(c: Scalar) -> dict[int, int]:
    """Read the virtual nominal masses after all renewals, including no-ops."""
    result = {}
    for bank in c._stack:
        result[bank.uid] = bank.core + bank.spare
        todo = [bank.heap]
        while todo:
            node = todo.pop()
            if node is not None:
                result[node.uid] = node.mass
                todo.extend((node.left, node.right))
    if c._archive:
        result[c._archive[0]] = 0
    return result


class BucketLSM:
    """Integer-key rows. A None value is a stored tombstone.

    Each call supplies at most B distinct keys. The input is normalized by
    the caller. Query charges count every published file, even if a key
    directory could in practice answer a negative probe more cheaply.
    """

    def __init__(self, B: int, *, audit=False):
        if type(B) is not int or B < 1:
            raise ValueError("B must be a positive integer")
        self.B = B
        self.audit = audit
        self.planner = Scalar()
        self.heads: dict[int, Head] = {}
        self.files: dict[int, File] = {}
        self.groups: dict[int, set[int]] = {}
        self.open: dict[int, dict[int, tuple[int, int]]] = {}
        self.work: dict[int, deque[Copy]] = {}
        self.clean: OrderedDict[int, Copy] = OrderedDict()
        self.serial = self.fid = self.stamp = self.high_water = 0
        self.total = Counter()

    def get(self, key: int):
        """Actually consult all visible immutable files. Latest version wins."""
        result = (0, None)
        for f in self.files.values():
            row = f.slots.get(key)
            if row is not None and row[0] > result[0]:
                result = row
        return result

    def scan(self, lo=None, hi=None):
        """Diagnostic ordered scan, outside the one point query per step."""
        return [(k, v) for k in sorted(self.heads) if
                (lo is None or lo <= k) and (hi is None or k < hi) and
                (v := self.get(k)[1]) is not None]

    def _add(self, stamp, data):
        self.fid += 1
        self.files[self.fid] = File(stamp, data, set(data))
        return self.fid

    def _retire(self, fid, step):
        obj = self.files.pop(fid)
        if fid in self.clean:
            old = self.clean.pop(fid)
            step.changes["canceled_gc"] += 1
            step.changes["discarded_gc_rows"] += old.paid
        return obj

    def _invalidate(self, key, step):
        h = self.heads.pop(key)
        self.groups[h.slot].remove(key)
        self.planner.decrease(h.handle, h.handle.price - 1)
        for table in self.open.values():
            table.pop(key, None)
        f = self.files[h.file]
        f.owners.remove(key)
        if not f.owners:
            self._retire(h.file, step)
        elif 2 * len(f.owners) < len(f.slots) and h.file not in self.clean:
            # Reserve key IDs only. Copy and payment happen incrementally.
            ids = deque((k, self.heads[k].serial) for k in sorted(f.owners))
            self.clean[h.file] = Copy(f.stamp, ids)
            step.changes["queued_gc"] += 1

    def _plan(self, parts, step):
        if len(parts) < 2:
            return
        parts.sort(key=lambda p: (p[0], p[1]))
        sums = list(accumulate(x for x, _, _ in parts))
        step.root_mass += sums[-1]
        limit = power(self.high_water // self.B)
        n = len(parts)
        stack = []
        while n >= 2:
            mass = sums[n - 1]
            j = bisect_left(sums, (mass + 1) // 2, 0, n)
            x = parts[j][0]
            rank = min(limit, power(x))
            degree = n - j + int(j > 0)
            assert 2 <= degree and (degree - 1) * rank <= mass
            stack.append((n, rank, mass, j, degree, x))
            n = j
        for n, rank, mass, j, degree, x in reversed(stack):
            self.stamp += 1
            table = self.open.setdefault(rank, {})
            for _, _, group in parts[:n]:
                for key in group:
                    table[key] = self.heads[key].serial, self.stamp
            if self.audit:
                step.issued.append((self.stamp, rank, mass, degree, x, j,
                                    tuple(sorted(self.heads[k].serial for _, _, g
                                                 in parts[:n] for k in g))))

    def _needed(self, key, serial, request, vacuum):
        h = self.heads.get(key)
        return h is not None and h.serial == serial and (
            h.file == vacuum if vacuum is not None else
            self.files[h.file].stamp < request.stamp)

    def _copy(self, request, budget, step, vacuum=None):
        used = 0
        while request.keys and used < budget:
            key, version = request.keys.popleft()
            if not self._needed(key, version, request, vacuum):
                step.changes["skipped_rows"] += 1
                continue
            # The one payload read and write for this row. A later overwrite
            # cannot refund transfers that are already in the prefix.
            h = self.heads[key]
            request.scratch[key] = self.files[h.file].slots[key]
            request.paid += 1
            used += 1
        return used

    def _commit(self, request, step, vacuum=None):
        assert not request.keys
        # Only unsealed rows can be detached. Metadata chooses the slots.
        slots = request.scratch
        for k in list(slots):
            if not self._needed(k, slots[k][0], request, vacuum):
                del slots[k]
                step.changes["discarded_copy_rows"] += 1
        if not slots:
            step.changes["superseded"] += 1
            return
        old = {self.heads[k].file for k in slots}
        assert all(self.files[fid].owners <= slots.keys() for fid in old)
        fid = self._add(request.stamp, slots)
        for key in slots:
            self.heads[key].file = fid
        for src in sorted(old):
            self._retire(src, step)
        step.changes["published_gc" if vacuum is not None else "published_merge"] += 1

    def _serve(self, step):
        for q in sorted(self.work):
            queue = self.work[q]
            budget = 18 * self.B
            # Spread a sealed cohort evenly over the rest of its window.
            needed = sum(len(job.keys) for job in queue)
            left = q - step.t % q
            rate = (needed + left - 1) // left
            assert rate <= budget
            step.loads[q] = 0
            while queue and step.loads[q] < rate:
                job = queue[0]
                step.loads[q] += self._copy(job, rate - step.loads[q], step)
                if not job.keys:
                    self._commit(queue.popleft(), step)
            if not queue:
                del self.work[q]
            elif left == 1:
                raise AssertionError("late bucket")

    def _seal(self, step):
        for q in sorted(self.open):
            if (step.t + 1) % q:
                continue
            table = self.open.pop(q)
            tasks = {}
            for k in sorted(table):
                v, stamp = table[k]
                h = self.heads[k]
                assert h.serial == v
                if self.files[h.file].stamp < stamp:
                    tasks.setdefault(stamp, deque()).append((k, v))
            assert q not in self.work
            size = sum(map(len, tasks.values()))
            assert size <= 18 * self.B * q
            if self.audit:
                step.sealed.append((q, size, tuple(sorted(tasks))))
            if tasks:
                self.work[q] = deque(Copy(s, tasks[s]) for s in sorted(tasks))

    def _reclaim(self, step):
        while self.clean and step.cleanup < self.B:
            fid = next(iter(self.clean))
            job = self.clean[fid]
            step.cleanup += self._copy(job, self.B - step.cleanup, step, fid)
            if not job.keys:
                self.clean.pop(fid)
                self._commit(job, step, fid)

    def tick(self, batch: Iterable[tuple[int, int | None]] = ()) -> Frame:
        return self._tick(list(batch), ())

    def _tick(self, entries, expire):
        if len(entries) > self.B or len({k for k, _ in entries}) != len(entries):
            raise ValueError("distinct keys and at most B rows required")
        if any(type(k) is not int or (v is not None and type(v) is not int)
               for k, v in entries):
            raise TypeError("expected integer keys and integer or tombstone values")
        prices = nominal(self.planner)
        n = len(entries)
        step = Frame(self.planner.time, n)
        for key in expire:
            if key in self.heads:
                self._invalidate(key, step)
        for key, _ in entries:
            if key in self.heads:
                self._invalidate(key, step)
        plan = self.planner.tick(n or None)
        assert len(plan.output) <= 1
        if n:
            self.stamp += 1
            raw = {}
            for key, value in entries:
                self.serial += 1
                raw[key] = self.serial, value
            fid = self._add(self.stamp, {k: raw[k] for k in sorted(raw)})
            for key in raw:
                self.heads[key] = Head(raw[key][0], plan.handle, plan.output[0].uid, fid)
        self.high_water = max(self.high_water, len(self.heads))
        for event in plan.output:
            parts = []
            for uid in event.inputs:
                group = self.groups.pop(uid)
                if group:
                    parts.append((prices[uid], uid, group))
            if n:
                parts.append((n, event.uid, set(raw)))
            self._plan(parts, step)
            union = set()
            for x, _, g in parts:
                assert x >= len(g)
                union.update(g)
                for k in g:
                    self.heads[k].slot = event.uid
            self.groups[event.uid] = union
        # A surviving handle needs the root only. Compress even a long-lived
        # cold handle so an expired chain cannot retain historical lot nodes.
        for head in self.heads.values():
            head.handle._lot = head.handle._lot.root()
        step.virtual = sum(bool(g) for g in self.groups.values())
        self._serve(step)
        self._seal(step)
        self._reclaim(step)
        step.published = len(self.files)
        step.stored = sum(len(f.slots) for f in self.files.values())
        step.partial = (sum(len(j.scratch) for q in self.work.values() for j in q)
                        + sum(len(j.scratch) for j in self.clean.values()))
        self.total.update(cost=step.cost, merge=sum(step.loads.values()),
                          cleanup=step.cleanup, probes=step.published,
                          births=n, virtual=step.virtual, root=step.root_mass)
        return step
