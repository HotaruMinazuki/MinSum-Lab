"""Online transfer from an arbitrary cover trajectory to lightest-first.

Input batches are masks of NEW versions. Prices are time-invariant additive.
In "budget" mode, each step's write cost is at most the reference write and
the number of runs is at most twice the size of a minimum reference subcover.
"count" transposes this tradeoff. "global" adds the batch as a candidate in
the common ordering, consistent with Figure 3's treatment of an oversized
input, and can spend one additional initial write.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from typing import Callable, Iterable


def bits(mask: int):
    while mask:
        v = mask & -mask
        yield v
        mask ^= v


def union(sets):
    out = 0
    for s in sets:
        out |= s
    return out


@dataclass(order=True, frozen=True, slots=True)
class Price:
    weight: F = F(0)
    copies: int = 0

    def __add__(self, rhs):
        return Price(self.weight+rhs.weight, self.copies+rhs.copies)

    def __sub__(self, rhs):
        return Price(self.weight-rhs.weight, self.copies-rhs.copies)


ZERO = Price()


def amount(mask, weight):
    x = weight(mask)
    if isinstance(x,float) or x < 0:
        raise ValueError("nonnegative exact weights required")
    return Price(F(x), mask.bit_count())


def coverage_tails(cover, universe, weight):
    """Exponential diagnostic. Never called by a scheduling decision."""
    price = lambda mask: amount(mask, weight)
    options = {0: 0}
    for file in cover:
        for old, count in tuple(options.items()):
            new = old | file
            options[new] = min(options.get(new,count+1),count+1)
    assert universe in options
    best = [ZERO]*(len(cover)+1)
    for mask, count in options.items():
        best[count] = max(best[count],price(mask))
    for i in range(1,len(best)):
        best[i] = max(best[i],best[i-1])
    return tuple(price(universe)-v for v in best)


def audit_tails(lf, reference, universe, weight, r):
    target = coverage_tails(reference,universe,weight)
    values = sorted(amount(s,weight) for s in lf)
    tails = [ZERO]
    for v in values:
        tails.append(tails[-1]+v)
    for k, budget in enumerate(target):
        assert tails[max(0,len(lf)-r*k)] <= budget, (k,lf,reference,tails,target)
    minimum = next(i for i,v in enumerate(target) if v == ZERO)
    assert len(lf) <= r*minimum
    return minimum


class Transfer:
    """A causal wrapper consuming only the reference's current cover."""
    def __init__(self, mode="budget", *, audit=False):
        if mode not in {"budget","count","global"}:
            raise ValueError("unknown LF mode")
        self.mode = mode
        self.r = 1 if mode == "count" else 2
        self.audit = audit
        self.universe = 0
        self.cover = self.prev_ref = ()
        self.cost = self.build = self.read = 0
        self.ref_build = self.ref_read = self.first = 0
        self.prices = {}
        self.checks = self.idle_merges = self.global_exclusions = 0

    def next(self, batch: int, reference: Iterable[int], weight: Callable[[int], F]):
        if batch < 0 or batch & self.universe:
            raise ValueError("invalid batch")
        ref = tuple(reference)
        all_now = self.universe | batch
        if (any(s <= 0 for s in ref) or union(ref) != all_now or
            len(set(ref)) != len(ref)):
            raise ValueError("reference is not a cover of precisely the current universe")
        if self.audit:
            for b in bits(all_now):
                w = weight(b)
                if b in self.prices and self.prices[b] != w:
                    raise ValueError("the fixed-weight transfer does not accept price changes")
                self.prices[b] = w
        q = amount(batch,weight)
        added = set(ref).difference(self.prev_ref)
        bill = sum((amount(s,weight) for s in added),ZERO)
        assert bill >= q
        global_sort = self.mode == "global"
        cap = bill if global_sort else bill-q
        candidates = list(self.cover)
        if batch and global_sort:
            candidates.append(batch)
        by_price = sorted((amount(s,weight), s) for s in candidates)
        spent = ZERO
        merge = 0 if global_sort else batch
        i = 0
        for value, file in by_price:
            if self.mode == "count":
                if spent >= cap or value > bill:
                    break
            elif spent+value > cap:
                break
            spent += value
            merge |= file
            i += 1

        untouched = [s for _,s in by_price[i:]]
        if global_sort and batch and batch in untouched and i >= 2:
            self.global_exclusions += 1
        if merge:
            untouched.append(merge)
        out = tuple(sorted(untouched))
        assert union(out) == all_now
        assert sum(s.bit_count() for s in out) == all_now.bit_count()
        if batch and not global_sort:
            assert sum(bool(batch&s) for s in out) == 1
            assert len(set(out).difference(self.cover)) == 1
        fee = sum((amount(s,weight) for s in set(out).difference(self.cover)),ZERO)
        if self.mode == "count":
            assert fee <= bill+bill
        elif self.mode == "global":
            assert fee <= bill+q
        else:
            assert fee <= bill
        assert len(out) <= self.r*len(ref)
        if self.audit:
            audit_tails(out,ref,all_now,weight,self.r)
            self.checks += 1
        self.idle_merges += int(not batch and out != self.cover)
        self.first += q.weight
        self.build += fee.weight
        self.read += len(out)
        self.cost = self.build+self.read
        self.ref_build += bill.weight
        self.ref_read += len(ref)
        self.universe, self.cover, self.prev_ref = all_now, out, ref
        return out


class Lightest:
    """sim.model.Policy adapter, for the fixed additive model only.

    The default reference is the five-competitive inherited-base implementation.
    No cover enumeration or evaluation of the dual enters this algorithm.
    """
    lift = False

    def __init__(self, mode="budget", *, reference=None, audit=False):
        if reference is None:
            from decline.lightest.static_reference import StaticWhole
            reference = StaticWhole(audit=audit)
        self.reference = reference
        self.transfer = Transfer(mode,audit=audit)

    def step(self,t,batch,cover,weight):
        if tuple(cover) != self.transfer.cover:
            raise ValueError("expected the previous LF cover")
        ref = self.reference.step(t,batch,self.transfer.prev_ref,weight)
        return self.transfer.next(batch,ref,weight)


def run_fixed(batches,mode="budget", *, audit=False):
    """Convenience adapter for fixed additive input. Alternative API is sim.run."""
    from sim.model import run
    policy = Lightest(mode,audit=audit)
    return run(batches,policy,lift=False),policy


if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.dont_write_bytecode = True
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
    for m in ("budget","count","global"):
        trace, policy = run_fixed([3,3,None,0,7,1,0,None,10,None],m,audit=True)
        a = policy.transfer
        print(m, "write", trace.build, "read",trace.read,
              "reference",a.ref_build,a.ref_read,"covers",trace.covers)

