"""Whole-file virtual scheduling with per-physical-file deletable filters.

No global key->latest table is maintained by Filtered. One in-flight batch
is sorted/deduplicated using transient space. All older key lookups go to
individual file sidecars. Physical rows never mutate. Prices and expiry
timestamps in this model are exact, query time is zero based.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heapify, heappop
from math import ceil
from random import Random


@dataclass(frozen=True, slots=True)
class Input:
    key: int
    size: Q | int
    expiry: int | None = None
    tombstone: Q | int = 0

    def price(self, t):
        if self.expiry is not None and self.expiry <= t:
            return self.tombstone
        return self.size


@dataclass(frozen=True, slots=True)
class Record:
    seq: int
    value: Input


class Run:
    """rows and origin tags are immutable. Only the sidecar can change."""
    def __init__(self, seq, typed, t, eps, key_bits, rng, cost, *,
                 individual=True, remember=False):
        self.seq, self.cost = seq, cost
        ordered = sorted(typed, key=lambda pair: pair[0].value.key)
        assert ordered and all(a[0].value.key < b[0].value.key
                               for a,b in zip(ordered, ordered[1:]))
        self.rows = tuple(r for r,_ in ordered)
        self.origin = tuple(int(tag) for _,tag in ordered)
        n = len(self.rows)
        self.b = (ceil(Q(n*seq*(seq+1))/eps) - 1).bit_length() if individual else 0
        self.masks = tuple(rng.getrandbits(key_bits) for _ in range(self.b))
        self.postings = {}
        self.memo = {} if remember else None
        self.alive = bytearray([1])*n
        self.balances = [Q(),Q()]
        self.drops = []
        for i,r in enumerate(self.rows):
            if individual:
                code = self.code(r.value.key)
                self.postings.setdefault(code,set()).add(i)
            self.balances[self.origin[i]] += r.value.price(t)
            if r.value.expiry is not None and t < r.value.expiry:
                self.drops.append((r.value.expiry,i))
        heapify(self.drops)
        cost['built_runs'] += 1
        cost['index_rows'] += n
        cost['seed_words'] += self.b
        self.bytes_at_birth = self.total
        cost['logical_writes'] += self.bytes_at_birth
        cost['expiry_entries'] += len(self.drops)

    @property
    def total(self):
        return self.balances[0] + self.balances[1]

    def code(self,key):
        self.cost['hash_rows'] += self.b
        result = 0
        for mask in self.masks:
            result = (result<<1) | ((key & mask).bit_count() & 1)
        return result

    def expire(self,t):
        while self.drops and self.drops[0][0] <= t:
            _, i = heappop(self.drops)
            self.cost['expiration_pops'] += 1
            if self.alive[i]:
                r = self.rows[i].value
                self.balances[self.origin[i]] -= r.size-r.tombstone
                self.cost['expiration_updates'] += 1

    def matches(self,i,key):
        self.cost['ram_candidates'] += 1
        if self.memo is not None and i in self.memo and self.memo[i] != key:
            self.cost['memo_skips'] += 1
            return False
        self.cost['point_probes'] += 1
        actual = self.rows[i].value.key
        if actual == key:
            return True
        self.cost['false_probes'] += 1
        if self.memo is not None:
            assert i not in self.memo
            self.memo[i] = actual
            self.cost['memo_live'] += 1
            self.cost['peak_memo'] = max(self.cost['peak_memo'],self.cost['memo_live'])
        return False

    def invalidate(self,key,t):
        self.cost['ram_filter_queries'] += 1
        code = self.code(key)
        slots = self.postings.get(code)
        if not slots:
            return False
        # Inspect the later candidates only until the first exact match.
        hit = None
        for i in slots:
            if self.matches(i,key):
                hit = i
                break
        if hit is None:
            return False
        slots.remove(hit)
        if not slots:
            del self.postings[code]
        self.clear(hit,t)
        return True

    def clear(self,hit,t):
        assert self.alive[hit]
        self.alive[hit] = 0
        if self.memo is not None and hit in self.memo:
            del self.memo[hit]
            self.cost['memo_live'] -= 1
            self.cost['memo_freed'] += 1
        self.balances[self.origin[hit]] -= self.rows[hit].value.price(t)
        self.cost['exact_invalidations'] += 1


@dataclass(slots=True)
class Piece:
    first: int
    mass: Q
    end: Q
    run: Run | None

    @property
    def live(self):
        return self.run.total if self.run else Q()


@dataclass(slots=True)
class Group:
    main: Piece
    g: Q
    # A transferred singleton can acquire a new logical role. Keeping a
    # mode on the group avoids changing any old record tag in that case.
    mode: str
    outer: list[Piece]

    @property
    def end(self):
        return self.main.end

    @property
    def due(self):
        return self.outer[0].end if self.outer else self.end

    @property
    def released(self):
        if self.mode == 'base' or self.main.run is None:
            return Q()
        if self.mode == 'head':
            return self.main.live
        return self.main.run.balances[1]


class Filtered:
    def __init__(self, epsilon=Q(1,4), key_bits=32, seed=None, remember=False):
        self.epsilon = Q(epsilon)
        self.key_bits, self.rng = key_bits, Random(seed)
        assert 0 < self.epsilon <= 1 and key_bits > 0
        self.groups = []
        self.archive = None
        self.clock = self.records = self.serial = 0
        self.cost = Counter()
        self.router = None
        self.remember = remember

    def physical(self):
        if self.archive is not None and self.archive.run is not None:
            yield self.archive.run
        for p in self.groups:
            for f in [p.main,*p.outer]:
                if f.run is not None:
                    yield f.run

    def output(self,forced,optional,fresh):
        sources = [(f.run,tag) for tag,fs in enumerate((forced,optional))
                   for f in fs if f.run is not None]
        if not fresh and len(sources) == 1:
            run,tag = sources[0]
            self.cost['reuse'] += 1
            self.cost['retag_head' if tag else 'retag_base'] += 1
            return run, ('head' if tag else 'base')
        typed = [(r,0) for r in fresh]
        for run,tag in sources:
            self.cost['retired_rows'] += len(run.rows)
            self.cost['retired_bytes'] += run.bytes_at_birth
            self.cost['retired_runs'] += 1
            for i,r in enumerate(run.rows):
                if run.alive[i]:
                    if self.router is not None:
                        self.router.uninstall(run,i)
                    typed.append((r,tag))
            if run.memo is not None:
                self.cost['memo_live'] -= len(run.memo)
                self.cost['memo_freed'] += len(run.memo)
                run.memo.clear()
        if not typed:
            return None,'base'
        self.serial += 1
        new = Run(self.serial,typed,self.clock,self.epsilon,
                  self.key_bits,self.rng,self.cost,individual=self.router is None,
                  remember=self.remember)
        if self.router is not None:
            self.router.install(new)
        return new,'stored'

    def event(self,s,fresh=(),first=None):
        self.cost['events'] += 1
        mandatory = []
        w = sum((r.value.price(self.clock) for r in fresh),Q())
        b, retired, a = Q(),Q(),s
        others, waiting = [], []
        for p in self.groups:
            if p.due > s:
                waiting.append(p)
                continue
            mandatory.append(p.main)
            for f in p.outer:
                if f.end <= s:
                    retired += f.mass
                    w += f.live
                    mandatory.append(f)
                else:
                    others.append(f)
            if p.end <= s:
                retired += p.main.mass
                w += p.main.live
            else:
                retired += p.main.mass-p.g
                w += p.released
                b += p.g
                a = max(a,p.end)
        if self.archive is not None:
            mandatory.append(self.archive)
        self.archive = None
        g,e = b+w,a+w
        assert b <= retired
        self.cost['issued'] += w
        self.cost['live'] += w-retired
        if not g:
            assert not others
            self.groups = waiting
            run,_ = self.output(mandatory,[],fresh)
            oldest = min([f.first for f in mandatory]+([first] if fresh else []))
            self.archive = Piece(oldest,Q(),s,run)
            assert self.archive.live == 0
            return
        keep = []
        for p in waiting:
            if p.end <= e:
                others.extend((p.main,*p.outer))
            else:
                keep.append(p)
        others.sort(key=lambda f:(f.end,f.first))
        used,k = Q(),0
        while k < len(others) and used + others[k].mass < g:
            used += others[k].mass
            k += 1
        optional = others[:k]
        run,mode = self.output(mandatory,optional,fresh)
        oldest = min([f.first for f in mandatory+optional]+([first] if fresh else []))
        self.groups = keep + [Group(Piece(oldest,g+used,e,run),g,mode,others[k:])]

    def step(self,batch):
        t = self.clock
        first = self.records
        local = {}
        for value in batch:
            self.cost['raw_inputs'] += 1
            assert 0 <= value.key < 1 << self.key_bits
            assert 0 <= value.tombstone <= value.size
            local[value.key] = Record(self.records,value)
            self.records += 1
        fresh = tuple(local.values())
        self.cost['input_winners'] += len(fresh)
        self.cost['batches'] += int(bool(fresh))
        for f in self.physical():
            f.expire(t)
            if self.router is None:
                for r in fresh:
                    f.invalidate(r.value.key,t)
        if self.router is not None:
            for r in fresh:
                self.router.invalidate(r.value.key,t)
            self.router.ensure(self.router.count + len(fresh))
        if fresh or any(p.due==t for p in self.groups):
            self.event(t,fresh,first)
        while self.groups:
            due = min(p.due for p in self.groups)
            if due >= t+1:
                break
            self.event(due)
        self.clock += 1
        files = list(self.physical())
        self.cost['logical_read'] += len(files)
        self.cost['peak_index_rows'] = max(
            self.cost['peak_index_rows'],sum(len(r.rows) for r in files))
        self.cost['peak_payload'] = max(
            self.cost['peak_payload'],sum(r.bytes_at_birth for r in files))
        self.cost['peak_files'] = max(self.cost['peak_files'],len(files))
        return tuple(f.rows for f in files)
