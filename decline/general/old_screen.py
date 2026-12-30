"""The previous-sample bound for General. Only old suffixes are checked.

The fresh batch always joins the first ordinary round, even after a
cancellation. Empty inputs still execute the scheduler but need no screen.
"""
from fractions import Fraction as Q
if __package__:
    from . import audit
    from .audit import union,bits
    from .elastic import Elastic
else:
    import audit
    from audit import union,bits
    from elastic import Elastic


class Old(Elastic):
    atomic_screen=True
    prior_only=True
    kappa=Q(7,3)
    h=Q(4,9)
    alpha=Q(3,14)
    cap=Q(12665,864)
    immediate_case=[10,42,8,27,29]

    def old_suffixes(self):
        if not self.batches[-1]:
            return
        prior=self.u^self.batches[-1]
        for batch in self.batches[:-1]:
            if batch:
                yield prior
                prior^=batch

    def screen(self):
        batch=self.batches[-1]
        self.reserve.append(Q())
        for s in self.old_suffixes():
            chosen=[(a,p) for p in self.pools for f in p.files for a in f.eligible(s)]
            amount=sum((self.c[a.mask] for a,p in chosen),Q())
            price=self.c[s]
            if amount<=self.kappa*price:
                continue
            assert price>0 and amount<=sum(a.mass for a,p in chosen)
            holder=max((p for a,p in chosen),key=lambda p:p.end)
            x=union(a.mask for a,p in chosen)
            assert not x&batch
            for a,p in chosen:
                assert not a.canceled
                a.canceled=True
            self.stats['canceled_atoms']+=len(chosen)
            for b in bits(x):
                assert self.fences[b]<=holder.end
                self.fences[b]=holder.end
            packets=[(x,price)]
            prior=self.sat.get(holder.owner.uid)
            if prior in holder.files:
                assert not prior.atoms and not prior.start_suffix&~s
                packets.extend(prior.bundles)
                holder.files.remove(prior)
                self.stats['replaced']+=1
            packet=self.make_file([],packets)
            packet.start_suffix=s
            assert not packet.duty&~s and self.c[packet.duty]<=price
            holder.files.append(packet)
            self.sat[holder.owner.uid]=packet
            self.P+=price
            break
        files=self.files()
        for s in self.old_suffixes():
            assert sum(self.c[a.mask] for f in files for a in f.eligible(s))<=self.kappa*self.c[s]
        self.snapshots.append({a.uid:f.uid for f in files for a in f.atoms if not a.canceled})
        self.state(self.u^batch,stable=False)
        return batch

    def step(self,t,batch,cover,weight):
        if t!=self.t+2 or self.u&batch:
            raise ValueError('out-of-order input')
        return self.advance([weight(s) for s in range((self.u|batch)+1)])


def bound(cls=Old):
    k,h,a=cls.kappa,cls.h,cls.alpha
    A=2+a/h+h+a
    beta=(A+2+h)/(k-1)
    buy=(1+k)*A+beta
    rent=A/a
    print('A, beta',A,beta)
    print('buy, rent',buy,rent,'max',float(max(buy,rent)))
    assert max(buy,rent)==cls.cap
    return buy,rent


if __name__=='__main__':
    assert bound()==(Q(12665,864),Q(1583,108))
    audit.CORE=Old
    audit.main()
