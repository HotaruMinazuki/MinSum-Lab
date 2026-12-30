"""A below-12 policy with at most 1777 value probes per nonempty batch
on average over every prefix. There may be queries on empty steps.
"""
from __future__ import annotations

from .few import Measured

SCALE = 4096
GIANT = 1024
GRID = 23
RATIOS = tuple((33**i,32**i) for i in range(GRID))


def layers(Y,z):
    """All crossings of odd multiples of L/SCALE with z < GIANT*L."""
    if not z:
        return
    x,step = SCALE*Y,SCALE*z
    high = 1 << ((x^(x+step)).bit_length()-1)
    L = 1 << ((z//GIANT).bit_length())
    while L<=min(high,step):
        if (x+L)//(2*L)!=(x+step+L)//(2*L):
            yield L
        L *= 2
    if high>step:
        yield high


def candidates(by_age,L):
    """Oldest age in each newly reached geometric load interval."""
    r=0
    for i,(_,S) in enumerate(by_age):
        changed=False
        while r<GRID:
            u,v=RATIOS[r]
            if S*(SCALE*v)<(SCALE*u-2*v)*L:
                break
            r+=1
            changed=True
        if changed:
            yield i
        if r==GRID:
            return


class Representative(Measured):
    """Exact and noisy prices have the same inherited interface as Measured."""

    def _fire(self,pool,stop,price):
        # Stage a single probe per marked atom. No price is read if the
        # schedule can jump without exposing a marked cross-snapshot atom.
        before={}
        for f in pool.targets:
            for p in f.parts:
                if p.token and p.number in self.marked and p.issued<self.m:
                    before[p.number]=min(p.token.age,before.get(p.number,self.m))
        self.pending=tuple(before.values())
        return super()._fire(pool,stop,price)

    def _event(self,amount,price,kind):
        if not amount:
            return
        self.stats[kind]+=1
        expansion=kind=='expansions'
        base=amount if expansion else 0
        old=self.m-1
        live=[(p,pool) for p,pool in self._parts() if p.token.age<old]
        by_age=[]
        total=0
        for p,_ in sorted(live,key=lambda item:-item[0].token.age):
            x=p.token
            total+=x.mass
            by_age.append((x.age,total))
        index={age:i for i,(age,_) in enumerate(by_age)}
        reps=() if expansion else self.pending
        if self.history:
            tokens=tuple(p.token for p,_ in live)
        chosen=-1
        K=0
        winner=None

        def test(i,label):
            nonlocal chosen,K,winner
            if i<=chosen or (i==0 and self.repacked):
                return
            self.stats[label]+=1
            j,S=by_age[i]
            p=price(j,old)
            if 22*p<9*S:
                chosen=i
                K=S
                winner=j,p

        for age in sorted(reps):
            test(index[age],'representatives')
        tested=set()
        weak=set()
        while base+K:
            start=K
            self.stats['rounds']+=1
            strong=start>=base
            self.stats['strong']+=int(strong)
            levels=0
            for L in layers(self.Y,base+start):
                if L in tested:
                    continue
                tested.add(L)
                if K>=2*L or SCALE*total<(SCALE-2)*L:
                    continue
                if strong:
                    levels+=1
                else:
                    weak.add(L)
                for pos in candidates(by_age,L):
                    test(pos,'grid')
            assert levels<=15 and len(weak)<=24
            if chosen>=0 and chosen+1<len(by_age):
                test(chosen+1,'adjacent')
            if K==start:
                break
        if winner:
            actual=self._cancel(live,*winner)
            assert K==actual
        if self.history:
            self.events.append((self.t,self.m,self.Y,base,kind,K,
                                tuple(sorted(tested)),tokens,winner,reps))
        self.Y+=base+K

    def _verify(self):
        super()._verify()
        s=self.stats
        assert s['representatives']<=528*self.m
        assert s['strong']<=2*self.m
        assert s['grid']<=(24+2*15)*GRID*self.m
        assert s['adjacent']<=5*self.m
        assert s['calls']<=1777*self.m
