"""Bound the number of live controller descriptions by the current key count.

A retired phase continues to accept invalidations while its survivors and
the old base are copied, one row per step. Tombstones stay in the key set.
"""
from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass
from typing import Iterable

from .bucket_lsm import BucketLSM, Frame


@dataclass(slots=True)
class Payment:
    current: Frame
    previous: Frame | None
    copy: int
    base_probe: int
    rows: int
    descriptors: int
    keys: int
    boundary: bool

    @property
    def moved(self):
        return self.current.moved + (self.previous.moved if self.previous else 0) + 2 * self.copy

    @property
    def probes(self):
        return self.current.published + (self.previous.published if self.previous else 0) + self.base_probe

    @property
    def cost(self):
        return self.probes + self.moved


class Phased:
    def __init__(self, B: int, *, audit=False):
        self.B, self.audit = B, audit
        self.current = BucketLSM(B, audit=audit)
        self.previous: BucketLSM | None = None
        self.keys = set()
        self.base = {}
        self.todo = deque()
        self.partial = {}
        self.length = 0
        self.total = Counter()

    def read(self, k):
        # User reads at arbitrary times may straddle a base handover.
        # Always inspect the full set of published runs.
        row = max(self.base.get(k, (0, None)), self.current.get(k))
        if self.previous is not None:
            row = max(row, self.previous.get(k))
        return row

    def scan(self, lo=None, hi=None):
        return [(k, v) for k in sorted(self.keys) if
                (lo is None or lo <= k) and (hi is None or k < hi) and
                (v := self.read(k)[1]) is not None]

    def tick(self, batch: Iterable[tuple[int, int | None]] = ()) -> Payment:
        entries = list(batch)
        now = self.current.tick(entries)
        self.keys.update(k for k, _ in entries)
        old = self.previous
        before = old._tick([], [k for k, _ in entries]) if old is not None else None
        copied = 0
        if old is not None:
            for k, _ in entries:
                self.partial.pop(k, None)
            key = self.todo.popleft()
            if key not in self.current.heads:
                if key in old.heads:
                    entry = old.heads[key]
                    self.partial[key] = old.files[entry.file].slots[key]
                else:
                    self.partial[key] = self.base[key]
                copied = 1
        if self.keys:
            self.length += 1
        boundary = bool(self.keys) and self.length == len(self.keys)
        # Answer this step against the old base and both controllers. The
        # immutable replacement, if complete, takes over between steps.
        rows = len(self.base) + len(self.partial) + now.stored + now.partial
        descriptors = len(self.current.groups)
        if before is not None:
            rows += before.stored + before.partial
            descriptors += len(old.groups)
        pay = Payment(now, before, copied, int(bool(self.base)), rows,
                      descriptors, len(self.keys), boundary)
        if old is not None and not self.todo:
            assert self.partial.keys() == self.keys - self.current.heads.keys()
            self.base, self.partial = self.partial, {}
            self.previous = None
            self.total["completed_bases"] += 1
        if boundary:
            assert self.previous is None and not self.partial and not self.todo
            self.todo = deque(sorted(self.keys))
            self.previous = self.current
            self.current = BucketLSM(self.B, audit=self.audit)
            self.current.serial = self.previous.serial
            self.length = 0
            self.total["phases"] += 1
        self.total.update(cost=pay.cost, moved=pay.moved, probes=pay.probes,
                          base_rows=copied, steps=1)
        return pay
