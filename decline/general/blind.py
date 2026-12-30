"""One value query per nonempty batch, no paid-price feedback.

The current quote covers either the full universe, the new batch itself,
or the new batch with a complete suffix of earlier batches. The algorithm
never receives the cost of an unqueried output.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass

from .linear import TICKS, Token
from .one import Residual, observed
from sim.model import amount, validate


@dataclass(slots=True, frozen=True)
class Offer:
    t: int
    start: int       # actual zero-based local suffix cutoff
    candidate: int   # proposed cutoff before checking the cooling intervals
    layer: int
    blocked: bool
    quote: int
    reset: bool


class Probed(Residual):
    packet_contains_fresh=True
    progress_time=72
    threshold=(4,5)
    max_queries=1

    def __init__(self, **kwargs):
        super().__init__(**kwargs)
        self.cooling = []
        if self.history:
            self.offers = []

    @property
    def accepted_mass(self):
        return self.stats['B0']+self.stats['P']

    def propose(self):
        candidate,L,_=self.probe(self.m)
        self.cooling=[(s,e,p) for s,e,p in self.cooling if e>128*self.t]
        warm=sum(p for s,_,p in self.cooling if s>=candidate)
        blocked=candidate<self.m and 32*warm>=5*L
        start=self.m if blocked else candidate
        return start,candidate,L,blocked

    def accept_offer(self,offer):
        assert not offer.reset
        old=self.m
        p=offer.quote
        self.cooling=[(s,e,p) for s,e,p in self.cooling if s<offer.start]
        self.cooling.append((old,128*self.t+5*p,p))
        candidate,L,delta=self.probe(old)
        assert candidate==offer.candidate and L==offer.layer
        self.clock+=delta
        self.last=self.t
        self.m+=1
        self.stats['calls']+=1
        live=[(a,pool) for pool in self.pools for f in pool.all_files()
              for a in f.parts if a.token]
        tokens=tuple(a.token for a,_ in live) if self.history else ()
        canceled=0
        if offer.start<old and 5*p<4*L:
            witness=(1<<self.m)-(1<<offer.start)
            canceled=self._cancel(live,old,offer.start,p,witness)
        else:
            now=TICKS*self.t
            self.stats['B0']+=p
            files=[]
            token=Token(1<<old,1<<old,p)
            end=self._activate([token],token.witness,now,files)
            self._book(now,end,files)
        self.increment=32*p+15*canceled
        if self.history:
            self.snapshots.append((self.t,self.clock,delta,L,tokens,candidate,
                                   p,canceled,offer.blocked))
        # The arrival has already been processed. Run this step's timer queue.
        return self.advance_floor(False)


class Blind:
    """Outputs batch masks. No previous-step prices are accepted."""

    def __init__(self,*,history=False,audit=False):
        self.t=self.m=self.anchor=self.M=0
        self.core=None
        self.history=history
        self.audit=audit
        self.stats=Counter()
        if history:
            self.epochs=[]

    def advance(self,fresh,price=None):
        """price(a,b) gives the exact current cost of batch ranks [a,b)."""
        return self.advance_floor(fresh,None if price is None else
                                  lambda i,j:int(64*amount(price(i,j))))

    def advance_observed(self,fresh,oracle=None):
        """oracle(a,b) may give any natural z satisfying |z-128*cost|<=1."""
        return self.advance_floor(fresh,None if oracle is None else
                                  lambda i,j:observed(oracle(i,j)))

    def advance_floor(self,fresh,oracle=None):
        """oracle(a,b) gives floor(64*cost). It is not used on an empty step."""
        if type(fresh) is not bool:
            raise TypeError("fresh must be a boolean")
        if fresh and oracle is None:
            raise ValueError("one quote is required for a nonempty batch")
        if fresh:
            self.m+=1
            if self.core is None:
                left=0
            else:
                start,candidate,L,blocked=self.core.propose()
                left=self.anchor+start
                assert 0<left<self.m
            v=oracle(left,self.m)
            if type(v) is not int or v<0:
                raise ValueError("expected an unsigned integer price")
            p=v+1
            self.stats['queries']+=1
            if self.core is None:
                self.anchor=self.m
                self.M=p
                self.core=Probed(history=self.history,audit=self.audit)
                self.stats['anchors']+=1
                if self.history:
                    self.epochs.append((self.t,self.anchor,p,self.core))
                current=()
            else:
                reset=19*(self.core.accepted_mass+p)>=self.M
                offer=Offer(self.t,start,candidate,L,blocked,p,reset)
                if self.history:
                    self.core.offers.append(offer)
                self.stats['blocked']+=int(blocked)
                self.stats['combined']+=int(start<self.core.m)
                if reset:
                    self.stats['resets']+=1
                    self.anchor=self.m
                    self.M=0
                    self.core=None
                    current=()
                else:
                    current=self.core.accept_offer(offer)
                    self.stats['accepted']+=1
                    assert 19*self.core.accepted_mass<self.M
        elif self.core is not None:
            current=self.core.advance_floor(False)
        else:
            current=()
        self.t+=1
        assert self.stats['queries']==self.m
        full=(1<<self.m)-1
        if not self.anchor:
            return ()
        result=((1<<self.anchor)-1,)+tuple(x<<self.anchor for x in current)
        return validate(result,full)
