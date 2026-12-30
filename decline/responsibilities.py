"""Partial responsibility transfers, with immutable overlapping physical files.

The logical atoms are disjoint. A file's content never changes, even after it
stops being responsible for some atoms. This policy targets general covers,
not the restricted whole-component model.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from .pools import Atom, Accounting, bits, total_mask, exact


@dataclass(frozen=True, slots=True)
class PartialParameters:
    wait: F = F(1)
    serve: F = F(1)
    c: F = F(5)
    bound: F = F(5)


@dataclass(slots=True)
class Element:
    schedule: Atom
    logical: int
    file: int | None = None


@dataclass(slots=True)
class Copy:
    mask: int
    obligations: set[int]


class PartialPools:
    """The pool key is its owner's activation rank. Atom and file IDs differ."""
    lift = True
    partial = True

    def __init__(self, *, audit=False, fast=True):
        self.p = PartialParameters()
        self.fast, self.audit = fast, audit
        self.t = self.rank = self.serial = self.universe = self.zero = 0
        self.now = F(0)
        self.book = Accounting()
        self.pools: dict[int,set[int]] = {}
        self.atoms: dict[int,Element] = {}
        self.files: dict[int,Copy] = {}
        self.weight = None
        self.guard = None
        self.past_guards = []
        self.history = []
        self.rows = []
        self.birth = {}
        self.stale_steps = self.moves = self.zero_attachments = 0
        self.rising_steps = 0
        self.saved_reads = 0

    def _weight(self, mask):
        return exact(self.weight(mask))

    def _end(self, i):
        return self.atoms[i].schedule.end

    def _mass(self, ids):
        return sum((self.atoms[i].schedule.mass for i in ids), F(0))

    def _threshold(self, owner):
        a = self.atoms[owner].schedule
        return a.old+a.mass

    def _detach(self, i):
        label = self.atoms[i].file
        if label is None:
            return
        copy = self.files[label]
        copy.obligations.remove(i)
        if not copy.obligations:
            del self.files[label]
        else:
            self.moves += 1
        self.atoms[i].file = None

    def _pack(self, owner, *, repair=False):
        """Write the owner and strict initial segment exactly once."""
        group = self.pools[owner]
        threshold = self._threshold(owner)
        prefix = set()
        cost = F(0)
        for i in sorted(group, key=lambda i: (self._end(i), i)):
            value = self.atoms[i].schedule.mass
            if cost+value >= threshold:
                break
            cost += value
            prefix.add(i)
        selected = prefix | {owner}
        physical = total_mask(self.atoms[i].logical for i in sorted(selected))
        fee = self._weight(physical)
        owner_w = self.atoms[owner].schedule.mass
        assert fee <= owner_w+cost <= owner_w+threshold
        for i in sorted(selected):
            self._detach(i)
        self.serial += 1
        self.files[self.serial] = Copy(physical, selected)
        for i in selected:
            self.atoms[i].file = self.serial
        self.book.merges += int(len(selected) > 1)
        if repair:
            self.book.repairs += fee
            self.book.repairs_count += 1
        else:
            assert fee >= owner_w
            self.book.prefixes += fee-owner_w

    def _release(self, fresh=0):
        """Process one simultaneous group of triggers. Return whether it ran."""
        chosen, residual, triggered = set(), [], 0
        for owner, group in list(self.pools.items()):
            ready = {i for i in group if self._end(i) <= self.now}
            if self._end(owner) > self.now and self._mass(ready) < self._threshold(owner):
                continue
            assert ready
            triggered += 1
            chosen.update(ready)
            group.difference_update(ready)
            if group:
                assert owner in group and self._mass(ready) >= self._threshold(owner)
                residual.append(owner)
                self.book.overflow += 1
            else:
                del self.pools[owner]
        if not chosen and not fresh:
            return False

        q = self.book
        q.synchronous += int(triggered > 1)
        old = self._mass(chosen)
        mask = fresh | total_mask(self.atoms[i].logical for i in sorted(chosen))
        mass = self._weight(mask)
        birth_cost = self._weight(fresh)
        assert mass <= old+birth_cost
        q.absorbed_drop += old+birth_cost-mass
        for i in sorted(chosen):
            self._detach(i)
            del self.atoms[i]

        if mass == 0:
            q.vanished += int(old > 0)
            if residual:
                # Attach new zero versions to a remaining root. Its original
                # service support and deadline do not change.
                target = min(residual)
                self.atoms[target].logical |= mask
                self.zero_attachments += 1
                before = q.repairs
                for owner in sorted(residual):
                    self._pack(owner, repair=True)
                assert q.repairs-before <= 2*old
            else:
                if not self.zero:
                    self.guard = (1 << (mask.bit_length()-1), self.now, self.now+old)
                self.zero |= mask
            return True

        if self.zero:
            if self.audit:
                self.past_guards.append((*self.guard, self.now))
            mask |= self.zero
            self.zero, self.guard = 0, None
        self.rank += 1
        start = self.now
        begin, end = start+old, start+old+mass
        assert all(self._end(owner) <= begin for owner in residual)
        left = (min(self.birth[b] for b in bits(mask) if self._weight(b) > 0)
                if self.audit else 0)
        a = Atom(mask, start, old, mass, begin, end, self.rank, left)
        if self.audit:
            self.history.append((a,1))
        self.atoms[self.rank] = Element(a, mask)
        moved = {self.rank}
        for owner in list(self.pools):
            if self._end(owner) <= end:
                moved.update(self.pools.pop(owner))
        self.pools[self.rank] = moved
        self._pack(self.rank)
        q.activations += 1
        q.positive_drops += int(mass < old+birth_cost)
        q.activation_mass += mass
        q.lifetimes += end-start
        return True

    def _settle(self, fresh=0):
        if self._release(fresh):
            while self._release():
                self.book.chained += 1

    def _check(self, left=False):
        def active(i):
            return self._end(i) > self.now or left and self._end(i) == self.now
        assert self._weight(self.zero) == 0
        scopes = {}
        for owner,group in self.pools.items():
            assert owner in group and active(owner)
            assert all(self._end(i) <= self._end(owner) for i in group)
            for i in group:
                assert i not in scopes
                scopes[i] = owner
            done = [i for i in group if not active(i)]
            assert self._mass(done) < self._threshold(owner)
            assert all(self.atoms[i].file == self.atoms[owner].file for i in done)
        assert scopes.keys() == self.atoms.keys()

        obligations = set()
        for label,copy in self.files.items():
            assert copy.obligations and not obligations & copy.obligations
            obligations |= copy.obligations
            assert len({scopes[i] for i in copy.obligations}) == 1
            assert any(active(i) for i in copy.obligations)
            for i in copy.obligations:
                node = self.atoms[i]
                assert node.file == label and node.logical & ~copy.mask == 0
        assert obligations == self.atoms.keys()
        mask = total_mask(n.logical for n in self.atoms.values())
        assert mask & self.zero == 0 and mask | self.zero == self.universe
        assert self._mass(self.atoms) + self.book.absorbed_drop == self.book.initial
        for n in self.atoms.values():
            assert self._weight(n.logical) <= n.schedule.mass
            assert self._weight(n.logical & ~n.schedule.mask) == 0

    def _jump(self, stop):
        """Skip equivalent singleton renewals without crossing another event."""
        if not self.fast or self.zero or not self.pools:
            return False
        owner = min(self.pools, key=self._end)
        if self.pools[owner] != {owner}:
            return False
        node = self.atoms[owner]
        a = node.schedule
        if (a.old != a.mass or self._weight(a.mask) != a.mass or
            self.files[node.file].mask != node.logical or node.logical != a.mask):
            return False
        period = a.end-a.start
        n = -((a.start-stop)//period)-1
        if n <= 0:
            return False
        other = min((self._end(i) for i in self.atoms if i != owner
                     and self._end(i) > self.now), default=None)
        if other is not None:
            n = min(n,-((a.end-other)//period)-1)
        if n <= 0:
            return False
        if self.audit:
            self.history.append((Atom(a.mask, a.end, a.mass, a.mass, a.begin+period,
                                      a.end+period, self.rank+1, a.left), n))
        q = self.book
        q.activation_mass += n*a.mass
        q.lifetimes += n*period
        q.activations += n
        q.skipped += n
        self.rank += n
        last = a.move(n)
        node.schedule = Atom(a.mask, last.start, a.mass, a.mass,
                             last.begin, last.end, self.rank, a.left)
        del self.atoms[owner], self.pools[owner]
        self.pools[self.rank] = {self.rank}
        self.atoms[self.rank] = node
        del self.files[node.file]
        self.serial += n
        self.files[self.serial] = Copy(a.mask, {self.rank})
        node.file = self.serial
        self.now = last.start
        return True

    def step(self, t, batch, cover, weight):
        if t != self.t+1 or self.now != t-1 or batch & self.universe:
            raise ValueError("invalid input sequence")
        self.t, self.weight = t, weight
        self.universe |= batch
        if self.universe & (self.universe+1):
            raise ValueError("use consecutive version numbers from zero")
        self.rank += 1
        if self.audit:
            row = tuple(self._weight(b) for b in bits(self.universe))
            assert not self.rows or all(n <= o for n,o in zip(row,self.rows[-1]))
            self.rows.append(row)
            for bit in bits(batch):
                self.birth[bit] = self.rank
        self.book.initial += self._weight(batch)
        self.book.universe_steps += int(bool(self.universe))
        self._settle(batch)
        stop = F(t)
        best, previous = None, None
        rose = False
        while self.now < stop:
            if self.audit:
                self._check()
            # Keep an actual snapshot from a positive-length stable segment.
            # Future virtual transitions use self.files, irrespective of best.
            snapshot = {copy.mask for copy in self.files.values()}
            if self.zero:
                snapshot.add(self.zero)
            if best is None or len(snapshot) <= len(best):
                best = snapshot
            if previous is not None and previous < len(snapshot):
                rose = True
            previous = len(snapshot)
            if self._jump(stop):
                continue
            nxt = min((self._end(i) for i in self.atoms if self._end(i) > self.now),
                      default=stop)
            finish = min(nxt,stop)
            if self.guard:
                paid = max(F(0),min(finish,self.guard[2])-self.now)
                self.book.guard_paid += paid
                self.book.guard_dual += finish-self.now-paid
            self.now = finish
            if self.now < stop:
                self._settle()
        if self.audit:
            self._check(left=True)
        self.rising_steps += int(rose)
        self.saved_reads += previous-len(best)
        out = best
        seen = 0
        for mask in out:
            seen |= mask
        assert seen == self.universe
        self.stale_steps += int(sum(mask.bit_count() for mask in out) > seen.bit_count())
        self.book.reads += len(out)
        self.book.writes += sum(self._weight(m) for m in out.difference(cover))
        self.weight = None
        return tuple(sorted(out))
