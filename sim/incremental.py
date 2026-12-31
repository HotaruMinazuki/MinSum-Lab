"""Incremental fixed-weight Min-Sum with metered reads and writes.

A row is a unit of transferable data. Each batch is already sorted. Repeated
values denote distinct rows and are all retained, not overwrite operations.
The only logical reference is the causal scalar Deadline controller.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from heapq import heappop, heappush
from typing import Iterable

from .scalar import Scalar


def power(x: int) -> int:
    """Largest dyadic integer <= x, clipped to 1 for the immediate path."""
    return 1 << max(0, x.bit_length() - 1)


@dataclass(eq=False, slots=True)
class Run:
    number: int
    size: int
    rank: int
    rows: list[int] = field(default_factory=list)


@dataclass(slots=True)
class Job:
    born: int
    out: Run
    sources: tuple[Run, ...]
    heads: list[tuple[int, int, int]] = field(default_factory=list)
    opening: int = 0
    refill: tuple[int, int] | None = None
    paid: int = 0

    @property
    def start(self):
        return self.born if self.out.rank == 1 else self.born + self.out.rank

    @property
    def due(self):
        return self.born + (1 if self.out.rank == 1 else 2 * self.out.rank)

    @property
    def mandatory(self):
        return self.start + self.out.rank // 2

    def transfer(self, limit: int) -> tuple[int, int]:
        """One credit reads a source row OR appends a row, never both."""
        reads = writes = 0
        target = self.out.rows
        size = self.out.size
        heads = self.heads
        sources = self.sources
        while reads + writes < limit and len(target) < size:
            if self.opening < len(sources):
                i = self.opening
                self.opening += 1
                j = 0
            elif self.refill is not None:
                i, j = self.refill
                self.refill = None
            else:
                val, i, j = heappop(heads)
                target.append(val)
                writes += 1
                if j + 1 < sources[i].size:
                    self.refill = i, j + 1
                continue
            heappush(heads, (sources[i].rows[j], i, j))
            reads += 1
        self.paid += reads + writes
        return reads, writes


@dataclass(slots=True)
class Frame:
    t: int
    births: int
    virtual_files: int
    virtual_build: int
    # Each record has (release, earliest, exclusive deadline, rank, output,
    # size, arity, final). No retired data rows are retained in these records.
    issued: list[tuple] = field(default_factory=list)
    work: list[tuple[int, int, int]] = field(default_factory=list)
    finished: list[int] = field(default_factory=list)
    files: int = 0
    pending: int = 0
    source_reads: int = 0
    merge_writes: int = 0
    lane_load: dict[int, int] = field(default_factory=dict)

    @property
    def moved(self):
        return self.births + self.source_reads + self.merge_writes

    @property
    def cost(self):
        return self.moved + self.files


@dataclass(slots=True)
class Lane:
    delayed: list = field(default_factory=list)
    warming: list = field(default_factory=list)
    ready: list = field(default_factory=list)


class Incremental:
    """The bound B, group multiplier and speed multiplier are known, m is not.

    State persists across calls. No cleanup fee is moved to a future frame.
    A scan under visible() sees the full immutable inputs until publication.
    """

    def __init__(self, bound: int, *, width: int = 1, speed: int = 1, pace: int = 8):
        if any(type(n) is not int or n < 1 for n in (bound, width, speed, pace)):
            raise ValueError("expected positive integer parameters")
        self.B, self.G, self.speed = bound, bound * width, speed
        self.group_bits = (self.G + 1).bit_length() - 1
        self.cap = 480 * self.speed * self.G
        self.pace = min(self.cap, pace * self.speed * self.G)
        self.planner = Scalar()
        self.front: dict[int, Run] = {}
        self.active: dict[int, Run] = {}
        self.lanes: dict[int, Lane] = {}
        self.pending = 0
        self.serial = 0
        self.volume = 0
        self.total = Counter()

    def visible(self):
        """Read-only view for point probes, ordered scans or independent checks."""
        return self.active.values()

    def queued(self):
        for lane in self.lanes.values():
            for _, _, job in lane.delayed:
                yield job
            for _, _, job in lane.warming:
                yield job
            for _, _, job in lane.ready:
                yield job

    def _run(self, size, rank):
        self.serial += 1
        return Run(self.serial, size, rank)

    def _issue(self, frame: Frame, sources: list[Run]) -> Run:
        sources.sort(key=lambda s: (s.size, s.number))
        group = (len(sources) - 1) % self.G + 1
        carry = None
        for end in range(group, len(sources) + 1, self.G):
            part = sources[max(0, end - self.G):end]
            if carry is not None:
                part.insert(0, carry)
            if len(part) == 1:
                carry = part[0]
                continue
            size = sum(s.size for s in part)
            final = end == len(sources)
            x = sources[end - 1].size
            rank = power((size // self.G if final else x) // self.speed)
            assert all(s.rank <= rank for s in part)
            carry = self._run(size, rank)
            job = Job(frame.t, carry, tuple(part))
            index = -1 if rank == 1 else (rank.bit_length() - 2) // self.group_bits
            lane = self.lanes.setdefault(index, Lane())
            heappush(lane.delayed, (job.start, carry.number, job))
            self.pending += 1
            frame.issued.append((job.born, job.start, job.due, rank,
                                 carry.number, size, len(part), final))
        assert carry is not None
        return carry

    def _serve(self, index: int, lane: Lane, frame: Frame):
        t = frame.t
        while lane.delayed and lane.delayed[0][0] <= t:
            _, order, job = heappop(lane.delayed)
            heappush(lane.warming, (job.mandatory, order, job))
        while lane.warming and lane.warming[0][0] <= t:
            _, order, job = heappop(lane.warming)
            heappush(lane.ready, (job.due, order, job))
        spent = 0
        while lane.ready or lane.warming or lane.delayed:
            queue = lane.ready or lane.warming or lane.delayed
            budget = (self.cap if lane.ready else self.pace) - spent
            if budget <= 0:
                break
            _, num, job = queue[0]
            assert job.born <= t < job.due
            if job.paid == 0 and any(s.number not in self.active for s in job.sources):
                if t < job.start:  # Optional advance work can never block mandatory work.
                    break
                raise RuntimeError("scheduled source is not yet published")
            r, w = job.transfer(budget)
            assert 0 < r + w <= budget
            spent += r + w
            frame.source_reads += r
            frame.merge_writes += w
            frame.work.append((num, r, w))
            if job.paid == 2 * job.out.size:
                assert not job.heads and job.refill is None
                assert len(job.out.rows) == job.out.size
                for s in job.sources:
                    del self.active[s.number]
                self.active[num] = job.out
                heappop(queue)
                self.pending -= 1
                frame.finished.append(num)
        if lane.ready and lane.ready[0][0] <= t + 1:
            raise RuntimeError("missed a publication deadline")
        frame.lane_load[index] = spent

    def tick(self, rows: Iterable[int] = ()) -> Frame:
        batch = list(rows)
        if len(batch) > self.B:
            raise ValueError("batch exceeds declared bound")
        if any(a > b for a, b in zip(batch, batch[1:])):
            raise ValueError("incoming run must already be sorted")
        t = self.planner.time
        n = len(batch)
        step = self.planner.tick(n or None)
        assert len(step.output) <= 1
        frame = Frame(t, n, step.files, step.build)
        self.volume += n
        for event in step.output:
            parts = [self.front.pop(i) for i in event.inputs]
            assert event.fresh == bool(n)
            if n:
                fresh = self._run(n, 1)
                fresh.rows = batch
                self.active[fresh.number] = fresh
                parts.append(fresh)
            out = self._issue(frame, parts)
            assert out.size == event.weight
            self.front[event.uid] = out
        for index, lane in sorted(self.lanes.items()):
            self._serve(index, lane, frame)
        frame.files = len(self.active)
        frame.pending = self.pending
        self.total.update(births=n, source_reads=frame.source_reads,
                          merge_writes=frame.merge_writes, probes=frame.files,
                          virtual_files=frame.virtual_files, virtual_build=frame.virtual_build,
                          cost=frame.cost, steps=1)
        return frame
