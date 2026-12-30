"""Sparse online implementation of frozen LSM projection, no version masks.

Input is a sequence of KV batches. Returned writes name the newest versions
to place in each immutable file, identified by zero-based insertion ordinal.
An ordinal denotes its entire same-key historical prefix in the logical
cover. Supplying bytes for these versions is a separate I/O responsibility.
The scheduler retains no values and never reads a data file.

    >>> from sim.model import KV
    >>> a = SparseLSM()
    >>> a.tick([KV("k",12), KV("k",2)]).made[0].versions
    (1,)
    >>> a.tick([KV.delete("k",1)]).build
    1
"""
from __future__ import annotations

from dataclasses import dataclass,field
import heapq
from typing import Iterable

from .model import KV,Number,amount
from .scalar import Handle,Scalar

Key = str | int


@dataclass(frozen=True,slots=True)
class Write:
    file: int
    sources: tuple[int,...]   # physical sources with a current version
    fresh: bool
    versions: tuple[int,...]  # metadata enumeration order, not key order
    weight: Number


@dataclass(frozen=True,slots=True)
class Change:
    made: tuple[Write,...]
    retired: tuple[int,...]
    files: int
    build: Number
    read: Number

    @property
    def cost(self):
        return self.build+self.read


@dataclass(slots=True)
class Counts:
    versions: int = 0
    overrides: int = 0
    elapsed_markers: int = 0
    stale_timers: int = 0
    timer_rebuilds: int = 0
    timer_rows: int = 0
    visited: int = 0
    reused: int = 0
    empty_images: int = 0
    written_files: int = 0
    dropped_files: int = 0
    collected: int = 0


@dataclass(slots=True,eq=False)
class _File:
    name: int | None = None
    original: int = 0
    active: list[Key] = field(default_factory=list)


@dataclass(slots=True)
class _Entry:
    index: int
    handle: Handle
    file: _File
    pos: int
    price: Number
    marker: Number
    expires: int | None

    def decrease(self,c,price):
        if price!=self.price:
            c.decrease(self.handle,self.handle.price-(self.price-price))
            self.price=price


class SparseLSM:
    """One slot per virtual file. Only live key heads are indexed.

    "Live" includes delete and expiry markers. The record's weight may be
    zero. Expiry refers to input step number (1-based), not query demand.
    """

    def __init__(self,*,collect: bool=False):
        # In the optional mode, retire a complete file on last head loss.
        # The corresponding virtual slot can survive as a zero-weight slot.
        self.collect=collect
        self.control=Scalar()
        self.stats=Counts()
        self.files=0
        self._heads: dict[Key,_Entry]={}
        self._slots: dict[int,_File]={}
        self._alarms: list[tuple[int,int,Key]]=[]

    def _advance_time(self,t):
        while self._alarms and self._alarms[0][0]<=t:
            expires,index,key=heapq.heappop(self._alarms)
            entry=self._heads[key]
            if entry.index!=index:
                self.stats.stale_timers+=1
                continue
            assert entry.expires==expires
            entry.decrease(self.control,entry.marker)
            entry.expires=None
            self.stats.elapsed_markers+=1

    def _forget(self,key,retired):
        old=self._heads.pop(key,None)
        if old is None:
            return
        old.decrease(self.control,0)
        self.stats.overrides+=1
        active=old.file.active
        tail=active.pop()
        if tail!=key:
            active[old.pos]=tail
            self._heads[tail].pos=old.pos
        if self.collect and not active:
            assert old.file.name is not None
            retired.append(old.file.name)
            old.file.name=None
            self.stats.collected+=1

    def _admit(self,t,fresh,handle):
        slot=_File()
        for key,(index,price,item) in fresh.items():
            when=item.expires if item.expires and item.expires>t else None
            if when is not None:
                heapq.heappush(self._alarms,(when,index,key))
            entry=_Entry(index,handle,slot,len(slot.active),price,item.tombstone,when)
            self._heads[key]=entry
            slot.active.append(key)
        return slot

    def _prune(self):
        # At most one current timer per key. If the heap doubles that
        # bound, at least half its rows are stale. Charge them once.
        if len(self._alarms)>2*len(self._heads):
            self.stats.timer_rows+=len(self._heads)
            self.stats.timer_rebuilds+=1
            self._alarms=[(x.expires,x.index,k) for k,x in self._heads.items()
                          if x.expires is not None]
            heapq.heapify(self._alarms)

    def _image(self,edit,batch,made,retired):
        donors=[]
        sources=[]
        consumed=[]
        for uid in edit.inputs:
            f=self._slots.pop(uid)
            if f.name is not None:
                consumed.append(f.name)
                if f.active:
                    sources.append(f.name)
                    donors.append(f)
            else:
                assert not f.active
        if edit.fresh:
            assert batch is not None and batch.active
            donors.append(batch)
        if (not edit.fresh and len(donors)==1
                and donors[0].original==len(donors[0].active)):
            # Same set as the previous file. Even if prices have fallen,
            # it is neither rewritten nor charged again.
            keep=donors[0]
            self._slots[edit.uid]=keep
            self.stats.reused+=1
            retired.extend(x for x in consumed if x!=keep.name)
            return
        retired.extend(consumed)
        target=_File()
        self._slots[edit.uid]=target
        if not donors:
            assert edit.weight==0
            self.stats.empty_images+=1
            return
        target.name=edit.uid
        out=[]
        price=0
        for source in donors:
            for key in source.active:
                v=self._heads[key]
                v.pos=len(target.active)
                v.file=target
                target.active.append(key)
                out.append(v.index)
                price+=v.price
        target.original=len(out)
        self.stats.visited+=len(out)
        assert price==edit.weight
        made.append(Write(edit.uid,tuple(sources),edit.fresh,tuple(out),price))

    def tick(self,batch: Iterable[KV] | KV | None=None,*,reads: Number=1) -> Change:
        """Accept current price changes, then emit one physical snapshot delta."""
        reads=amount(reads)
        t=self.control.stats.steps+1
        rows=() if batch is None else ((batch,) if isinstance(batch,KV) else batch)
        fresh={}
        idx=self.stats.versions
        for item in rows:
            if not isinstance(item,KV):
                raise TypeError("expected KV or a finite batch of KV versions")
            expired=item.expires is not None and item.expires<=t
            price=item.tombstone if expired else item.size
            fresh[item.key]=(idx,price,item)
            idx+=1
        self._advance_time(t)
        self.stats.versions=idx
        retired=[]
        for key in fresh:
            self._forget(key,retired)
        w=sum(price for _,price,_ in fresh.values()) if fresh else None
        ans=self.control.tick(w,reads=reads)
        incoming=self._admit(t,fresh,ans.handle) if fresh else None
        self._prune()
        made=[]
        for edit in ans.output:
            self._image(edit,incoming,made,retired)
        self.stats.written_files+=len(made)
        self.stats.dropped_files+=len(retired)
        self.files+=len(made)-len(retired)
        assert len(self._slots)==ans.files and 0<=self.files<=ans.files
        assert not self.collect or self.files<=len(self._heads)
        return Change(tuple(made),tuple(retired),self.files,sum(a.weight for a in made),reads*self.files)
