"""Mask-free Deadline implementation, including sparse decreases.

One input to tick() is a batch TOTAL (None means no arrival). For dynamic
weights keep each returned Handle as long as it may be repriced. decrease()
routes a reduction to the owning base, prefix, outer file, or archive.
The controller never traverses an existing file's records. It returns the
step's final materializations, each described by input file IDs.

    >>> c = Scalar()
    >>> a = c.tick(10)
    >>> c.decrease(a.handle, 6)
    >>> b = c.tick(1, reads=4)
    >>> (a.build, b.read, b.files)
    (10, 8, 2)

Nonnegative integer and Fraction data only, no floating point. Snapshot
merges may use arbitrary fan-in. A database must additionally price the
version oracle, file reads, memory, buffers, WAL and actual storage.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import ceil

from .model import Number,Trace,amount


@dataclass(slots=True,eq=False)
class _Lot:
    first: int
    live: Number
    count: int = 1
    parent: _Lot | None = None

    def root(self):
        x = self
        while x.parent is not None:
            if x.parent.parent is not None:
                x.parent = x.parent.parent
            x = x.parent
        return x


def _join(a: _Lot | None, b: _Lot | None):
    """Root arguments only. Leaders hold current prices, never nominal ones."""
    if a is None:
        return b
    if b is None:
        return a
    assert a is not b and a.parent is None and b.parent is None
    if a.count < b.count:
        a,b = b,a
    b.parent = a
    a.count += b.count
    a.first = min(a.first,b.first)
    a.live += b.live
    return a


class Handle:
    """A persistent reference to one inserted batch for future reductions."""
    __slots__ = ("_owner","_lot","_price")

    def __init__(self,owner,lot):
        self._owner,self._lot,self._price = owner,lot,lot.live

    @property
    def price(self):
        return self._price


@dataclass(slots=True,eq=False)
class _Node:
    uid: int
    group: _Lot
    mass: Number
    end: Number
    rank: int = 1
    left: _Node | None = None
    right: _Node | None = None


def _meld(a: _Node | None,b: _Node | None):
    if a is None:
        return b
    if b is None:
        return a
    if a.end>b.end or (a.end==b.end and a.group.first>b.group.first):
        a,b = b,a
    a.right = _meld(a.right,b)
    if a.left is None or a.left.rank<a.right.rank:
        a.left,a.right = a.right,a.left
    a.rank = 1 if a.right is None else a.right.rank+1
    return a


@dataclass(slots=True,eq=False)
class _Bank:
    uid: int
    base: _Lot
    core: Number
    rider: _Lot | None
    spare: Number
    end: Number
    heap: _Node | None
    earliest: int = 0
    due: Number = 0
    second: Number | None = None

    def wake(self):
        return self.end if self.heap is None else self.heap.end

    def donate(self,heap):
        """An adopted main file will never separately release its prefix."""
        node = _Node(self.uid,_join(self.base,self.rider),self.core+self.spare,self.end)
        return _meld(_meld(heap,node),self.heap)


@dataclass(slots=True,frozen=True)
class Merge:
    uid: int
    inputs: tuple[int,...]
    fresh: bool
    weight: Number


@dataclass(slots=True,frozen=True)
class Step:
    handle: Handle | None
    output: tuple[Merge,...]
    files: int
    build: Number
    read: Number

    @property
    def cost(self):
        return self.build+self.read


@dataclass(slots=True)
class Counts:
    steps: int = 0
    batches: int = 0
    rounds: int = 0
    decreases: int = 0
    selected: int = 0
    transfers: int = 0
    skipped: int = 0
    physical: int = 0
    skipped_writes: int = 0
    max_fanin: int = 0
    peak_files: int = 0


class Scalar:
    """Online scalar policy. One step accepts the current reading demand.

    Reductions are applied before calling tick, individually or per batch.
    A handle may only be used with its original controller. The price of an
    already created physical file is never charged again after a reduction.
    """

    def __init__(self):
        self.time = 0
        self.files = 0
        self.last = 0
        self.stats = Counts()
        self._identity = object()
        self._stack: list[_Bank] = []
        self._archive: tuple[int,_Lot] | None = None

    def decrease(self,handle: Handle,new_price: Number):
        """Replace the remaining price of the *original batch* by new_price."""
        if not isinstance(handle,Handle) or handle._owner is not self._identity:
            raise ValueError("foreign batch handle")
        price = amount(new_price)
        if price > handle._price:
            raise ValueError("batch weight increased")
        handle._lot.root().live -= handle._price-price
        handle._price = price
        self.stats.decreases += 1

    def _push(self,b):
        stack = self._stack
        t = b.wake()
        if not stack or t < stack[-1].due:
            b.earliest = len(stack)
            b.second = stack[-1].due if stack else None
            b.due = t
        else:
            p = stack[-1]
            b.earliest,b.due = p.earliest,p.due
            b.second = t if p.second is None else min(t,p.second)
        assert not stack or b.end < stack[-1].end
        stack.append(b)

    def _jump(self,limit):
        s = self._stack
        b = s[-1]
        if self._archive or b.earliest!=len(s)-1 or b.heap:
            return
        stop = limit if b.second is None else min(limit,b.second)
        weight = b.base.live + (b.rider.live if b.rider else 0)
        if weight and b.end+weight<stop:
            n = ceil(Fraction(stop-b.end,weight))-1
            self.stats.skipped += n
            s.pop()
            self._push(_Bank(b.uid,_join(b.base,b.rider),weight,None,0,b.end+n*weight,None))

    def _event(self,t,fresh,actions):
        s,stats = self._stack,self.stats
        stats.rounds += 1
        boundary = s[-1].earliest if s and s[-1].due==t else len(s)
        start = t
        take = fresh
        retain = heap = None
        carry = 0
        old = []
        while len(s)>boundary:
            b = s.pop()
            if b.wake()>t:
                heap = b.donate(heap)
                stats.transfers += 1
                continue
            assert b.wake()==t
            old.append(b.uid)
            take = _join(take,b.rider)
            start = max(start,b.end)
            node = b.heap
            while node and node.end<=t:
                take = _join(take,node.group)
                old.append(node.uid)
                node = _meld(node.left,node.right)
            if b.end==t:
                assert node is None
                take = _join(take,b.base)
            else:
                retain = _join(retain,b.base)
                carry += b.core
                heap = _meld(heap,node)

        assert take is not None
        w = take.live
        core = w+carry
        end = start+w
        base = _join(retain,take)
        if self._archive:
            old.append(self._archive[0])
            base = _join(base,self._archive[1])
            self._archive = None
        extra = None
        spare = 0
        if core:
            while s and s[-1].end<=end:
                b = s.pop()
                assert b.wake()>t
                heap = b.donate(heap)
                stats.transfers += 1
            while heap and spare+heap.mass<core:
                old.append(heap.uid)
                extra = _join(extra,heap.group)
                spare += heap.mass
                stats.selected += 1
                heap = _meld(heap.left,heap.right)
        else:
            assert heap is None and base.live==0
        if fresh is None and len(old)==1:
            uid = old[0]
        else:
            self.last += 1
            uid = self.last
            self.files += 1-len(old)
            value = base.live + (extra.live if extra else 0)
            actions[uid] = Merge(uid,tuple(old),fresh is not None,value)
        if core:
            self._push(_Bank(uid,base,core,extra,spare,end,heap))
        else:
            self._archive = (uid,base)

    def _collapse(self,actions):
        """Eliminate temporary same-step outputs in one pass over event edges."""
        dependencies = {i for x in actions.values() for i in x.inputs if i in actions}
        for uid,action in actions.items():
            if uid in dependencies:
                continue
            leaves = []
            work = list(action.inputs)
            fresh = action.fresh
            while work:
                i = work.pop()
                if i in actions:
                    work.extend(actions[i].inputs)
                    fresh |= actions[i].fresh
                else:
                    leaves.append(i)
            self.stats.max_fanin = max(self.stats.max_fanin,len(leaves)+int(fresh))
            yield Merge(uid,tuple(leaves),fresh,action.weight)

    def tick(self,batch: Number | None=None, *, reads: Number=1) -> Step:
        """Return delta of the *final* snapshot, exactly as billed by the model."""
        reads = amount(reads)
        fresh = None
        if batch is not None:
            value = amount(batch)
            self.stats.batches += 1
            fresh = _Lot(self.stats.batches,value)
        handle = Handle(self._identity,fresh) if fresh else None
        actions = {}
        if fresh is not None:
            self._event(self.time,fresh,actions)
        stop = self.time+reads
        while self._stack and self._stack[-1].due < stop:
            self._jump(stop)
            self._event(self._stack[-1].due,None,actions)
        self.time = stop
        out = tuple(self._collapse(actions)) if actions else ()
        self.stats.physical += len(out)
        self.stats.skipped_writes += len(actions)-len(out)
        self.stats.steps += 1
        self.stats.peak_files = max(self.stats.peak_files,self.files)
        return Step(handle,out,self.files,sum(action.weight for action in out),self.files*reads)


def stream(weights):
    """Score a static stream in scalar space, without retaining the version IDs."""
    c = Scalar()
    build = read = peak = 0
    for weight in weights:
        result = c.tick(weight)
        build += result.build
        read += result.read
        peak = max(peak,result.build)
    return Trace(build,read,(),None,c.stats.peak_files,peak,c.stats.physical,c.stats.steps)
