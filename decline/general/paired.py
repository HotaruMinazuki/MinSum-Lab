"""One or two successive immutable renewals at the same coordinate."""
from fractions import Fraction as Q
if __package__:
    from .single import Single
else:
    from single import Single


class Paired(Single):
    paired=True
    alpha=Q(3,16)
    h=Q(1,3)
    kappa=Q(17,7)
    ratio=Q(5,14)
    carry=Q(1325,912)
    cap=Q(53861,4560)

    def __init__(self):
        super().__init__()
        self.matched=Q()
        self.defer=False

    def plan(self,p):
        if self.defer:
            # The second file is already fixed and mature. The intermediate
            # segment has duration zero, no premerge and no new packet.
            return
        super().plan(p)

    def release(self,p,f):
        self.events+=1
        assert f.end<=self.now
        p.files.remove(f)
        self.retired+=f.mass
        horizon=p.end
        v=horizon-self.now
        if v:
            self.stats['early']+=1
        for a in f.atoms:
            assert a.end<=self.now and a.retire is None
            a.retire=self.t
            a.event=self.events
        if f.duty and self.c[f.duty]:
            self.activate(f.duty,horizon,f.main)
            return self.pools[-1]
        if f.duty:
            self.park(f.duty)
        else:
            self.stats['ghost']+=1
        self.retired_empty+=f.mass
        self.V0+=v
        if p.files:
            if not any(p.owner in h.atoms for h in p.files):
                assert not v
                self.stats['ownerless']+=1
            self.plan(p)
            return p
        assert not v
        self.pools.remove(p)
        return None

    def renew(self,p):
        before=self.V+self.V0
        _,when,a,target=self.plans[p.owner.uid]
        v=p.end-self.now
        q=target.mass
        self.matched+=a
        f=self.close(p,True)
        assert f is target and when==self.now
        if a and v>self.h*a:
            left,right=p.files[:2]
            other=right if target is left else left
            assert target in (left,right) and left.mass==a
            assert other.end<=self.now and v<=self.h*(q+other.mass)
            r=other.mass
            assert 0<r<=q
            if r>=self.ratio*q:
                self.defer=True
                old=len(self.pools)
                intermediate=self.release(p,other)
                self.defer=False
                assert intermediate is not None and target in intermediate.files
                self.stats['pairs']+=1
                self.stats['pairs_absorb']+=len(self.pools)<old
                self.stats['pairs_ghost_first']+=not other.duty
                self.stats['pairs_ghost_second']+=not target.duty
                self.release(intermediate,target)
                waits=self.V+self.V0-before
                assert waits<=2*v+self.alpha*r
                assert a+waits<=self.carry*(q+r)
                return
            self.stats['single_at_crossing']+=1
        assert a+v<=self.carry*q
        self.release(p,target)

    def check_bounds(self):
        K=sum(a.mass for a in self.atoms if a.canceled)
        assert self.kappa*self.P<=K<=self.B0+self.P
        assert self.retired<=self.W+self.P
        assert self.matched+self.V+self.V0<=self.carry*self.retired
        assert self.prefix_sum+2*self.master==self.closed+sum(
            a+2*(self.now-s) for s,_,a,target in self.plans.values())
        assert self.prefix_sum+2*self.master<=self.alpha*self.W/self.h+self.matched
        assert self.extra<=self.paid<=self.B0+self.P+self.fee
        assert self.fee<=self.prefix_sum
        assert self.virtual<=self.areas+2*self.master
        assert self.areas<=self.V+self.alpha*self.W
        assert self.rawbuild<=self.extra
        A=self.carry+self.alpha/self.h+self.alpha
        assert self.paid+self.virtual<=self.B0+A*self.W+(1+self.carry)*self.P


def bound(cls=Paired):
    k,a,h,r=cls.kappa,cls.alpha,cls.h,cls.ratio
    C=max(1+h*(1+r),2*h+(1+a*r)/(1+r))
    assert C==cls.carry
    A=C+a/h+a
    D=1+C
    buy=1+(1+k)*A+(A+D)/(k-1)
    rent=A/a
    print('C, A, D, buy, rent, smoothed rent',C,A,D,buy,rent,rent+cls.epsilon*buy)
    assert buy==cls.cap and rent+cls.epsilon*buy<=buy


if __name__=='__main__':
    bound()
