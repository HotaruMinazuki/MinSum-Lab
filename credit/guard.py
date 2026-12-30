"""O(current keys) metadata scheduler for LSM. See GUARD.md for the hand proof.

Version IDs are consecutive from zero in arrival order. Input records are
(key, timestamp), with no rollbacks and with strictly increasing timestamps
between batches of one key. A batch itself may be unordered. Deletion means a
new head (tombstone). A caller supplies a current quote and, optionally, the
number of blocks actually written by each new table. Values stay in external
files. Only current version IDs and fixed-size descriptors are kept here.

The bounded guard policy intentionally changes the historical virtual path.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Callable, Iterable, Iterator, NamedTuple


class Head(NamedTuple):
    key: int
    stamp: int
    version: int


class Stored(NamedTuple):
    handle: int
    rows: int
    paid: int


class Live(NamedTuple):
    file: Stored
    heads: tuple[int, ...]


class Write(NamedTuple):
    handle: int
    inputs: tuple[int, ...]
    use_batch: bool
    rows: tuple[int, ...]


class Result(NamedTuple):
    denominator: int
    current: tuple[Live, ...]
    writes: tuple[Write, ...]
    retired: tuple[int, ...]
    input_blocks: int
    output_blocks: int


@dataclass(slots=True)
class Stats:
    steps: int = 0
    nonempty: int = 0
    queries: int = 0
    events: int = 0
    births: int = 0
    singles: int = 0
    multiple: int = 0
    skipped: int = 0
    inherit_empty: int = 0
    merged_prefix: int = 0
    dropped: int = 0
    peak_stored: int = 0
    peak_virtual: int = 0
    guards_seen: int = 0
    relabelled: int = 0
    probes: int = 0
    input_blocks: int = 0
    output_blocks: int = 0
    # Proof counters, measured in units of the current denominator.
    issued: int = 0
    released: int = 0
    purged: int = 0
    active: int = 0
    output_units: int = 0

    def scale(self, by: int) -> None:
        self.issued *= by
        self.released *= by
        self.purged *= by
        self.active *= by
        self.output_units *= by


@dataclass(slots=True)
class _Row:
    v: int
    nxt: _Row | None = None


class _Bag(NamedTuple):
    head: _Row | None
    tail: _Row | None
    units: int

    def rows(self) -> Iterator[int]:
        row = self.head
        while row is not None:
            yield row.v
            row = row.nxt


_EMPTY = _Bag(None, None, 0)


def _join(a: _Bag, b: _Bag) -> _Bag:
    """Consume both lists and concatenate them in constant time."""
    if a.head is None:
        return b
    if b.head is None:
        return a
    assert a.tail is not None and a.tail.nxt is None
    a.tail.nxt = b.head
    return _Bag(a.head, b.tail, a.units + b.units)


def _bag(rows: Iterable[int], prices: dict[int, int]) -> _Bag:
    first = last = None
    units = 0
    for v in rows:
        if v in prices:
            row = _Row(v)
            if last is None:
                first = row
            else:
                last.nxt = row
            last = row
            units += prices[v]
    return _Bag(first, last, units)


class _File(NamedTuple):
    token: int
    rows: _Bag
    mass: int
    end: int

    def priority(self):
        return self.end, self.token


@dataclass(slots=True)
class _Heap:
    f: _File
    rank: int = 1
    left: _Heap | None = None
    right: _Heap | None = None


def _meld(a: _Heap | None, b: _Heap | None) -> _Heap | None:
    """Destructive leftist meld. Nodes are never shared by live heaps."""
    if a is None:
        return b
    if b is None:
        return a
    if b.f.priority() < a.f.priority():
        a, b = b, a
    a.right = _meld(a.right, b)
    if a.left is None or (a.right and a.left.rank < a.right.rank):
        a.left, a.right = a.right, a.left
    a.rank = 1 + (a.right.rank if a.right else 0)
    return a


def _walk(h: _Heap | None) -> Iterator[_File]:
    stack = [h] if h else []
    while stack:
        a = stack.pop()
        yield a.f
        if a.left:
            stack.append(a.left)
        if a.right:
            stack.append(a.right)


@dataclass(slots=True)
class _Pool:
    token: int
    base: _Bag
    prefix: _Bag
    g: int
    p: int
    end: int
    outer: _Heap | None
    wake: int = 0
    index: int = 0
    runner_up: int | None = None

    def deadline(self) -> int:
        return self.outer.f.end if self.outer else self.end

    def main(self) -> _File:
        """Called only when ownership leaves the pool."""
        return _File(self.token, _join(self.base, self.prefix), self.g + self.p, self.end)


def denominator(step: int, keys: int) -> int:
    return 1 << (10 * (keys + 1) * (step + 1) * (step + 2)).bit_length()


Quote = Callable[[int, Head, int], int]
Blocks = Callable[[int, tuple[int, ...]], int]


class Guard:
    """No history log. An empty batch still consumes one query interval."""

    def __init__(self, *, skip: bool = True, check: bool = True):
        self.skip = skip
        self.check = check
        self.stats = Stats()
        self.directory: dict[int, Head] = {}
        self.prices: dict[int, int] = {}
        self.book: dict[int, Stored] = {}
        self.origin: dict[int, int] = {}
        self.pools: list[_Pool] = []
        self.next_version = 0
        self.next_file = 1
        self.den = 1

    def _push(self, q: _Pool):
        stack = self.pools
        t = q.deadline()
        if not stack or t < stack[-1].wake:
            q.wake, q.index = t, len(stack)
            q.runner_up = stack[-1].wake if stack else None
        else:
            old = stack[-1]
            q.wake, q.index = old.wake, old.index
            q.runner_up = t if old.runner_up is None else min(t, old.runner_up)
        assert not stack or q.end < stack[-1].end
        stack.append(q)

    def _sweep(self, factor: int, refresh: bool):
        """Remove every fully dead pool and all dead outer files but its first."""
        old, self.pools = self.pools, []
        for p in old:
            def update(a):
                return _bag(a.rows(), self.prices) if refresh else a
            root = p.outer.f.token if p.outer else None
            base, prefix = update(p.base), update(p.prefix)
            has_head = bool(base.units or prefix.units)
            heap = None
            for f in _walk(p.outer):
                rows = update(f.rows)
                mass = factor * f.mass
                if rows.units or f.token == root:
                    has_head |= bool(rows.units)
                    node = _Heap(_File(f.token, rows, mass, factor*f.end))
                    heap = _meld(heap, node)
                else:
                    self.stats.purged += mass
                    self.stats.dropped += 1
            if not has_head:
                self.stats.purged += factor*(p.g + p.p)
                self.stats.dropped += 1
                if heap:
                    assert heap.f.token == root and not heap.left and not heap.right
                    self.stats.purged += heap.f.mass
                    self.stats.dropped += 1
                continue
            if heap:
                assert heap.f.token == root
                self.stats.guards_seen += int(not heap.f.rows.units)
            self._push(_Pool(p.token, base, prefix, factor*p.g, factor*p.p, factor*p.end, heap))

    def _rotate(self, limit: int):
        """Only skip singleton renewals strictly before the next outside trigger."""
        p = self.pools[-1]
        if p.index != len(self.pools)-1 or p.outer:
            return
        until = min(limit, p.runner_up) if p.runner_up is not None else limit
        t, w = p.end, p.base.units + p.prefix.units
        assert w > 0
        if t+w >= until:
            return
        count = (until-t-1)//w
        assert count > 0 and t+count*w < until <= t+(count+1)*w
        self.pools.pop()
        self._push(_Pool(p.token, _join(p.base, p.prefix), _EMPTY, w, 0, t+count*w, None))
        self.stats.skipped += count
        self.stats.issued += count*w
        self.stats.released += p.g+p.p+(count-1)*w

    def _event(self, s: int, fresh: _Bag):
        stack, audit = self.pools, self.stats
        audit.events += 1
        group = fresh
        inherited = _EMPTY
        older = 0
        g_old = retired = token = 0
        start = s
        heap = None
        floor = stack[-1].index if stack and stack[-1].wake == s else len(stack)
        while len(stack) > floor:
            p = stack.pop()
            if p.deadline() > s:
                heap = _meld(heap, _meld(_Heap(p.main()), p.outer))
                continue
            assert p.deadline() == s
            older += 1
            token = p.token
            start = max(start, p.end)
            group = _join(group, p.prefix)
            taken = p.p
            q = p.outer
            while q and q.f.end == s:
                older += 1
                group = _join(group, q.f.rows)
                taken += q.f.mass
                q = _meld(q.left, q.right)
            if p.end == s:
                assert q is None
                taken += p.g
                group = _join(group, p.base)
            else:
                assert taken >= p.g
                g_old += p.g
                inherited = _join(inherited, p.base)
                heap = _meld(heap, q)
            retired += taken
        w = group.units
        g, end = g_old+w, start+w
        assert g_old <= retired and s < end <= s+g
        audit.issued += w
        audit.released += retired
        audit.inherit_empty += int(not w)
        while stack and stack[-1].end <= end:
            p = stack.pop()
            assert p.deadline() > s
            heap = _meld(heap, _meld(_Heap(p.main()), p.outer))
        prefix, extra = _EMPTY, 0
        while heap and extra + heap.f.mass < g:
            older += 1
            audit.merged_prefix += 1
            extra += heap.f.mass
            prefix = _join(prefix, heap.f.rows)
            heap = _meld(heap.left, heap.right)
        if fresh.units or older > 1:
            token = self.next_file
            self.next_file += 1
        assert token and (older or fresh.units)
        self._push(_Pool(token, _join(inherited, group), prefix, g, extra, end, heap))
        if fresh.units:
            audit.births += 1
        elif older > 1:
            audit.multiple += 1
        else:
            audit.singles += 1

    def layout(self):
        """Yield (virtual token, current IDs) in heap traversal order."""
        for p in self.pools:
            yield p.token, tuple(p.base.rows()) + tuple(p.prefix.rows())
            for f in _walk(p.outer):
                yield f.token, tuple(f.rows.rows())

    def _commit(self, blocks: Blocks | None) -> Result:
        audit, step = self.stats, self.stats.steps
        result, outputs = [], []
        book, origin = {}, {}
        kept, scanned = set(), set()
        paid = read = count = 0
        for token, heads in self.layout():
            count += 1
            if not heads:
                continue
            prior = {self.origin[x] for x in heads if x in self.origin}
            new = any(x not in self.origin for x in heads)
            old = next(iter(prior)) if len(prior) == 1 else None
            if token in self.book or (
                    old is not None and not new and self.book[old].rows == len(heads)):
                assert old is not None and not new
                file = self.book[old]
                kept.add(old)
                audit.relabelled += int(old != token)
            else:
                assert scanned.isdisjoint(prior)
                scanned.update(prior)
                size = blocks(step, heads) if blocks else len(heads)
                if type(size) is not int or size < 0:
                    raise ValueError("invalid block charge")
                paid += size
                audit.output_units += sum(self.prices[x] for x in heads)
                read += sum(self.book[t].paid for t in prior)
                file = Stored(token, len(heads), size)
                inputs = tuple(sorted(self.book[t].handle for t in prior))
                outputs.append(Write(token, inputs, new, heads))
            for x in heads:
                assert x not in origin
                origin[x] = token
            result.append(Live(file, heads))
            book[token] = file
        assert scanned.isdisjoint(kept)
        assert origin.keys() == self.prices.keys()
        retired = tuple(sorted(f.handle for t, f in self.book.items() if t not in kept))
        self.book, self.origin = book, origin
        audit.probes += len(book)
        audit.input_blocks += read
        audit.output_blocks += paid
        audit.peak_stored = max(audit.peak_stored, len(book))
        audit.peak_virtual = max(audit.peak_virtual, count)
        return Result(self.den, tuple(result), tuple(outputs), retired, read, paid)

    def _verify(self):
        audit, K = self.stats, len(self.directory)
        boundary = audit.steps*self.den
        previous, token_set = None, set()
        mass = 0
        for p in self.pools:
            assert previous is None or previous > p.end
            previous = p.end
            assert boundary <= p.deadline() <= p.end
            assert 0 <= p.p < p.g
            assert p.base.units <= p.g and p.prefix.units <= p.p
            assert p.token not in token_set
            token_set.add(p.token)
            if p.outer:
                assert p.p + p.outer.f.mass >= p.g
            live = p.base.units + p.prefix.units
            mass += p.g+p.p
            for f in _walk(p.outer):
                assert p.deadline() <= f.end <= p.end
                assert f.token not in token_set
                token_set.add(f.token)
                assert f.rows.units or f.token == p.outer.f.token
                assert f.rows.units <= f.mass
                live += f.rows.units
                mass += f.mass
            assert live
        assert len(self.prices) == len(self.origin) == K
        assert len(self.book) <= K and len(self.pools) <= K
        assert len(token_set) <= 3*K
        assert audit.issued == audit.released + audit.purged + mass
        if K:
            assert audit.output_units + self.den + 2*(mass+audit.purged) <= 4*audit.issued
            assert audit.probes * self.den <= audit.issued
        assert audit.births == audit.nonempty
        assert audit.multiple <= audit.nonempty
        assert audit.singles <= audit.multiple + audit.steps
        assert audit.input_blocks + sum(f.paid for f in self.book.values()) <= audit.output_blocks
        audit.active = mass

    def advance(self, batch: Iterable[tuple[int,int]], quote: Quote,
                blocks: Blocks | None = None) -> Result:
        """One interval, from arrivals to explicit read/reuse/write commands.

        quote(i, Head(key, stamp, version), d) supplies the nonnegative
        numerator at denominator d. blocks(i, version_ids) supplies the
        actual number of blocks in the immutable output file. If omitted,
        one block per stored row is used for the optional ledger.
        """
        step = self.stats.steps
        winners = {}
        for key, stamp in batch:
            previous = self.directory.get(key)
            if previous is not None and previous.stamp >= stamp:
                raise ValueError("version order must increase across batches")
            candidate = winners.get(key)
            if candidate is not None and candidate.stamp == stamp:
                raise ValueError("equal stamps for one key")
            if candidate is None or candidate.stamp < stamp:
                winners[key] = Head(key, stamp, self.next_version)
            self.next_version += 1
        self.directory.update(winners)
        d = denominator(step, len(self.directory))
        factor, remainder = divmod(d, self.den)
        assert not remainder
        self.stats.scale(factor)
        self.den = d
        prices = {}
        for head in self.directory.values():
            z = quote(step, head, d)
            if type(z) is not int or z < 0:
                raise ValueError("expected a nonnegative integer quote")
            x = head.version
            prices[x] = min(z+1, self.prices[x]*factor) if x in self.prices else z+1
        self.stats.queries += len(prices)
        self.prices = prices
        self._sweep(factor, True)
        if winners:
            self.stats.nonempty += 1
            self._event(step*d, _bag((h.version for h in winners.values()), prices))
        limit = (step+1)*d
        while self.pools and self.pools[-1].wake < limit:
            if self.skip:
                self._rotate(limit)
            self._event(self.pools[-1].wake, _EMPTY)
        self._sweep(1, False)
        result = self._commit(blocks)
        self.stats.steps += 1
        if self.check:
            self._verify()
        return result

