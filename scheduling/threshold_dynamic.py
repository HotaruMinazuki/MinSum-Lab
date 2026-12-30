"""Nonincreasing record weights with exact rational service scaling.

Scaled service lengths are the internal weights. Multiplication by lam
converts a scaled weight to a physical write cost.
"""
from fractions import Fraction as Q
from threshold import Threshold
from served_dynamic import Decaying
from served import split_paid, File


class Scaled(Threshold):
    def __init__(self,alpha=Q(571,780)):
        super().__init__()
        self.alpha = Q(alpha)
        if not 0<self.alpha<=1:
            raise ValueError('alpha must be in (0,1]')
        self.lam = 1/self.alpha
        self.rate = 1+2*self.lam
        self.factor = max(3+self.alpha,self.rate)

    @property
    def cost(self):
        return self.lam*self.writes+self.reads

    def next(self,batch=()):
        return self.next_row(tuple(self.lam*x for x in self.weights)+tuple(batch))

    def next_row(self,row):
        return Decaying.next_row(self,(self.alpha*Q(x) for x in row))

    def accounting(self):
        return (self.lam*self.built+self.area+self.free+self.zero_credit+
                self.potential()-self.rate*self.H-self.lam*self.drop)

    def reserve_credit(self,D,A,c,m):
        assert m-c<=A<=D
        return self.lam*D+A+self.rate*c-self.lam*m

    def verify_payment(self,credit,l,v,m,U):
        # Both endpoints of the possible loss interval are sufficient.
        for d in (0,U):
            assert credit-l+self.rate*(U-d)+self.lam*d >= (1+self.lam)*(v+m-d)

    def settle(self,p):
        s = self.now
        K = p.balance(s)
        wait = p.cap-s
        selected, = [g for g in p.files if g.mask in p.chosen]
        rest = [g for g in p.files if g.mask not in p.chosen]
        ready,future = split_paid(selected.units,s)
        w = sum((x.mass for x in ready),Q(0))
        d = p.nominal-w if p.mode!='solo' else Q(0)
        assert 0<=d and K+self.rate*w+self.lam*d >= (1+self.lam)*(wait+w)
        self.drop += d
        if d:
            self.stats['loss_'+p.mode] += 1
            self.records.append((p.mode,s,p.nominal,w,wait,K,d,p.unpaid))
        if p.mode=='solo':
            assert not future and not rest and wait==0
        else:
            self.stats['supplements'] += int(w>0)
        # p.unpaid stores the original early service length c. When c=0
        # the old baseline still has exactly the current pool deadline.
        if not selected.mass and not p.unpaid:
            self.archive(selected.mask,wait)
            if not rest:
                assert not wait
                return None,[]
            anchor = rest.pop(0)
            assert anchor.end==p.cap
            return anchor,rest
        if not selected.mass:
            self.stats['retained_dead_anchor'] += 1
        new = self.issue(ready,p.cap,'renew')
        return File(selected.mask,tuple(future)+new,p.cap+w),rest

    def audit(self):
        assert self.drop<=self.expired==self.B0-sum(self.weights)
        assert self.H+self.E<=self.B0+self.S
        assert self.accounting()<=0
        assert self.J<=self.free and self.transition<=self.zero_credit
        assert self.writes<=self.built and self.reads<=self.area+self.G+self.J+self.transition
        assert self.cost<=self.rate*(self.B0+self.S)+self.lam*self.B0+self.G
        paid = [Q(0)]*len(self.weights)
        for k in range(self.t,-1,-1):
            excess = Q(0)
            for i,y in enumerate(self.duals[k]):
                paid[i] += y
                excess += max(0,paid[i]-(self.rows[k][i] if self.born[i]<k else 0))
            assert excess<=self.t+1-k
            self.stats['columns'] += 1
        self.stats['prefixes'] += 1


def run(rows,alpha=Q(571,780)):
    a = Scaled(alpha)
    return a,[a.next_row(row) for row in rows]
