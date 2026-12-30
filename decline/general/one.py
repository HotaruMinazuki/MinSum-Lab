"""One interval quote and the previous mandatory build's paid price.

One.commit is a batch mask which the controller irrevocably outputs on
each nonempty step. Its paid price is only needed before processing the
next step. Quoted replaces this one feedback value with a second quote.
"""
from __future__ import annotations

from collections import Counter

from .linear import Three, Token, crossed
from sim.model import amount, union, validate


def observed(z):
    if type(z) is not int or z<0:
        raise ValueError("expected a nonnegative integer observation")
    return z//2


class Residual(Three):
    """One epoch's subproblem after excluding its permanent first file."""

    progress_time=40
    threshold=(2,3)

    def probe(self, old):
        delta=self.increment+self.progress_time*64*(self.t-self.last) if old else 0
        L=crossed(self.clock,delta)
        start=old
        if L:
            numerator,denominator=self.threshold
            load=[0]*old
            for pool in self.pools:
                for f in pool.all_files():
                    for x in f.tokens():
                        load[x.age]+=x.mass
            total=0
            for j in range(old-1,-1,-1):
                total+=load[j]
                if denominator*total>=numerator*L:
                    start=j
                    break
        return start,L,delta

    def _decision(self,price):
        old=self.m-1
        value=price(old,self.m)
        start,L,delta=self.probe(old)
        assert start==self.proposed and value<=self.quote
        self.clock+=delta
        self.last=self.t
        live=[(p,pool) for pool in self.pools for f in pool.all_files()
              for p in f.parts if p.token]
        tokens=tuple(p.token for p,_ in live) if self.history else ()
        canceled=0
        if start<old and 3*self.quote<L:
            witness=(1<<self.m)-(1<<start)
            canceled=self._cancel(live,old,start,self.quote,witness)
        if self.history:
            self.snapshots.append((self.t,self.clock,delta,L,tokens,start,
                                   self.quote,canceled,value))
        return value,1<<old,canceled

    def accept(self,start,quote,payment):
        self.proposed,self.quote=start,quote
        def actual(a,b):
            assert a==self.m-1 and b==self.m
            return payment-1
        return self.advance_floor(True,actual)


class One:
    """Each quote uses nonempty batch ranks [a,b). Each return is a cover."""

    max_queries=1

    def __init__(self,*,audit=False,history=False):
        self.t=self.m=self.anchor=self.M=self.J=self.commit=0
        self.pending=None
        self.cover=()
        self.audit=audit
        self.history=history
        self.stats=Counter()
        self.core=None
        if history:
            self.epochs=[]
            self.decisions=[]

    def _settle(self,previous):
        if self.pending is None:
            if previous is not None:
                raise ValueError("no previous mandatory build is awaiting a price")
            return
        new_anchor,start,quote=self.pending
        if type(previous) is not int or previous<0:
            raise ValueError("supply the previous mandatory build's paid price")
        paid=previous+1
        if new_anchor:
            self.anchor=self.m
            self.M=paid
            self.J=0
            self.cover=()
            self.core=Residual(audit=self.audit,history=self.history)
            self.stats['anchors']+=1
            self.stats['V']+=paid
            if self.history:
                self.epochs.append((self.t-1,self.anchor,paid,self.core))
        else:
            value=min(paid,quote)
            self.J+=value
            assert 19*self.J<self.M
            self.cover=self.core.accept(start,quote,value)
            self.stats['J']+=value
        self.pending=None

    def _advance(self,fresh,price):
        if type(fresh) is not bool:
            raise TypeError("fresh must be a boolean")
        start=quote=None
        previous=self.m
        if fresh:
            self.m+=1
            if self.core is not None:
                start,_,_=self.core.probe(self.core.m)
                quote=price(self.anchor+start,self.m)
        full=(1<<self.m)-1
        reset=fresh and (self.core is None or 19*(self.J+quote)>=self.M)
        if reset:
            self.commit=full
            result=(full,)
        else:
            output=[]
            if self.core is not None:
                output.append((1<<self.anchor)-1)
                output.extend(f<<self.anchor for f in self.cover)
            self.commit=(1<<previous) if fresh else 0
            if self.commit:
                output.append(self.commit)
            result=tuple(output)
        if fresh:
            self.pending=(reset,start,quote)
        elif self.core is not None:
            self.cover=self.core.advance_floor(False)
        if self.history:
            self.decisions.append((reset,self.M,self.J,self.commit,quote))
        self.t+=1
        return validate(result,full)

    def advance_floor(self,fresh,oracle=None,previous=None):
        """oracle and previous use floor(64*w); previous is last step's commit."""
        self._settle(previous)
        def price(a,b):
            if oracle is None:
                raise ValueError("this step requires an interval oracle")
            x=oracle(a,b)
            if type(x) is not int or x<0:
                raise ValueError("expected an unsigned integer price")
            self.stats['queries']+=1
            return x+1
        return self._advance(fresh,price)

    def advance(self,fresh,price=None,previous=None):
        """Exact raw values. After an empty step, leave previous=None."""
        def floor(a,b):
            return int(64*amount(price(a,b)))
        return self.advance_floor(fresh,floor if price is not None else None,
                                  None if previous is None else int(64*amount(previous)))

    def advance_observed(self,fresh,oracle=None,previous=None):
        """Both inputs use observations satisfying |z-128*w| <= 1."""
        return self.advance_floor(fresh,
                                  None if oracle is None else lambda a,b: observed(oracle(a,b)),
                                  None if previous is None else observed(previous))


class Quoted(One):
    """At most two interval quotes, no feedback. Same proof as One."""

    max_queries=2

    def __init__(self,**kwargs):
        super().__init__(**kwargs)
        self.saved=None

    def advance_floor(self,fresh,oracle=None,previous=None):
        if previous is not None:
            raise ValueError("Quoted does not use externally supplied feedback")
        self._settle(self.saved)
        self.saved=None
        cache={}
        def price(a,b):
            if (a,b) not in cache:
                if oracle is None:
                    raise ValueError("this step requires an interval oracle")
                z=oracle(a,b)
                if type(z) is not int or z<0:
                    raise ValueError("expected an unsigned integer price")
                cache[a,b]=z+1
            return cache[a,b]
        result=self._advance(fresh,price)
        if fresh:
            start=0 if self.pending[0] else self.m-1
            self.saved=price(start,self.m)-1
        self.stats['queries']+=len(cache)
        assert len(cache)<=2
        return result
