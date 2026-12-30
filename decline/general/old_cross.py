"""Linear suffix aggregation plugged into the independent Strong clock.

Only the adapter below was written here. The active scheduling, premerge,
timer, and frozen-carrier routines come from scheduling/general_strong.py.
"""
from collections import Counter
from fractions import Fraction as Q
from random import Random
from cross import Strong,compare,cases,random_case
from old_screen import Old
from old_examples import tight,gap,packets
from audit import weighted,union


class ByBirth(Strong):
    kappa=Q(7,3)
    h=Q(4,9)
    alpha=Q(3,14)
    factor=Q(12665,864)

    def screen(self):
        new=self.batches[-1]
        found=0
        records=[]
        if new:
            bill=Counter()
            for pool in self.pools:
                for f in pool.files:
                    for a in f.atoms:
                        if not a.canceled:
                            records.append((a,pool))
                            bill[a.oldest]+=self.c[a.mask]
            # A whole suffix contains the atom exactly when the suffix
            # contains the oldest bit in its responsibility mask.
            suffix=0
            rate=Q()
            for batch in reversed(self.batches[:-1]):
                if not batch:
                    continue
                suffix|=batch
                while batch:
                    bit=batch&-batch
                    batch^=bit
                    rate+=bill[bit]
                if rate>self.kappa*self.c[suffix]:
                    found=suffix
        if found:
            targets=[(a,p) for a,p in records if a.oldest&found]
            owner=max((p for _,p in targets),key=lambda p:p.end)
            must=union(a.mask for a,p in targets)
            p=self.c[found]
            assert not must&~found
            for a,pool in targets:
                a.canceled=True
            prior=self.special.get(owner.owner.uid)
            parts=[(must,p)]
            if prior in owner.files:
                owner.files.remove(prior)
                assert not prior.start_suffix&~found
                parts+=prior.bundles
            packet=self.make_file([],parts)
            packet.start_suffix=found
            self.special[owner.owner.uid]=packet
            owner.files.append(packet)
            self.P+=p
        self.K=sum(a.mass for a in self.atoms if a.canceled)
        assert self.kappa*self.P<=self.K<=self.B0+self.P
        self.snapshots.append({a.uid:f.uid for f in self.files() for a in f.atoms
                               if not a.canceled})
        self.state(self.u^new,stable=False)
        return new


def main():
    meter=Counter()
    for rows,_ in cases(Random(222)):
        compare(rows,meter,Old,ByBirth)
    rng=Random(4723)
    for _ in range(360):
        rows,_=random_case(rng)
        compare(rows,meter,Old,ByBirth)
    for example in (tight,gap,packets):
        compare(example()[0],meter,Old,ByBirth)
    compare(weighted(Old.immediate_case),meter,Old,ByBirth)
    compare(weighted([15,10,100,1]+[None]*18,discount=1),meter,Old,ByBirth)
    # The same age may include several records, so oldest-bit bucketing
    # must move all of them before the suffix check.
    for _ in range(60):
        rows,_=random_case(rng)
        compare(rows[::2],meter,Old,ByBirth)
    print('constants',Old.kappa,Old.alpha,Old.h)
    print(dict(meter))
    assert meter['immediate'] and meter['advanced']
    print('PASS')


if __name__=='__main__':
    main()
