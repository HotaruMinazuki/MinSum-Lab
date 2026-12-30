"""Paired renewals, zero prices handled exactly, no smoothing."""
from fractions import Fraction as Q
if __package__:
    from .audit import union
    from .joint import BundleFile
    from .paired import Paired,bound
else:
    from audit import union
    from joint import BundleFile
    from paired import Paired,bound


class Natural(Paired):
    alpha=Q(14,75)
    h=Q(10,31)
    kappa=Q(22,9)
    ratio=Q(23,66)
    carry=Q(1468,1023)
    epsilon=Q()
    cap=Q(6532014,554125)

    def __init__(self,*,check=False):
        super().__init__()
        self.check=check

    def park(self,x):
        assert x and not self.c[x] and not x&self.zero
        self.zero|=x
        assert self.c[self.zero]==0
        self.archive=self.real[self.zero]
        self.stats['zero_actions']+=1

    def make_file(self,atoms,bundles):
        # The archive is a distinct immutable component. Frozen carriers
        # may overlap it, but need never be retrofitted to cover its growth.
        self.files_created+=1
        mask=union(a.mask for a in atoms if not a.canceled)|union(b for b,p in bundles)
        self.paid+=self.c[mask]
        carrier=self.real[mask]
        f=BundleFile(self.files_created,atoms,bundles,carrier)
        assert self.c[mask]<=f.mass
        self.real_carrier[f.uid]=carrier
        return f

    def check_bounds(self):
        K=sum(a.mass for a in self.atoms if a.canceled)
        assert self.kappa*self.P<=K<=self.B0+self.P
        assert self.retired<=self.W+self.P
        assert self.matched+self.V+self.V0<=self.carry*self.retired
        assert self.prefix_sum+3*self.master==self.closed+self.closed_time+sum(
            a+3*(self.now-s) for s,_,a,target in self.plans.values())
        assert self.prefix_sum+3*self.master<=self.alpha*self.W/self.h+self.matched
        assert self.rawbuild==self.extra<=self.paid<=self.B0+self.P+self.fee
        assert self.fee<=self.prefix_sum
        assert self.virtual<=self.areas+3*self.master+self.idle
        assert self.areas<=self.V+self.alpha*self.W
        A=self.carry+self.alpha/self.h+self.alpha
        assert self.paid+self.virtual<=self.B0+A*self.W+(1+self.carry)*self.P+self.idle


if __name__=='__main__':
    bound(Natural)
