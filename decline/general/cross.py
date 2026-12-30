"""Coordinate-by-coordinate comparison to scheduling/general_strong.py.

The tests instantiate both policies with the identical rational constants.
They share the envelope routine and the Atom/Pool/File record types.
"""
from collections import Counter
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.append(str(Path(__file__).resolve().parents[2]/'scheduling'))
from elastic import Elastic
from general_strong import Strong,Weighted as RemoteWeighted,Atomic as RemoteAtomic
from weighted import Weighted
from atomic_screen import Atomic
from check_general_strong import cases
from audit import random_case,weighted
from sim.setopt import evaluate


class Same(Elastic):
    kappa,alpha,h=Strong.kappa,Strong.alpha,Strong.h


def compare(rows,meter,left,right):
    a=left()
    b=right(check=False)
    for t,r in enumerate(rows):
        first=a.advance(r)
        second=b.advance(r)
        assert first==second,(t,first,second,r)
        assert (a.Q,a.extra,a.budget,a.fee)==(b.C,b.build,b.allocated,b.pack_fee)
        assert a.snapshots[-1]==b.snapshots[-1]
        for k in ('W','P','V','M0','B0','paid','master','areas','events','zero'):
            assert getattr(a,k)==getattr(b,k),(t,k)
        assert [(z.uid,z.mask,z.canceled,z.retire,z.event,z.start,z.end) for z in a.atoms]==[
            (z.uid,z.mask,z.canceled,z.retire,z.event,z.start,z.end) for z in b.atoms]
        meter['steps']+=1
    assert evaluate(rows,[tuple(sorted(z)) for z in a.actual]).cost==b.trace().cost
    meter['cases']+=1
    meter['events']+=a.events
    meter['nonempty_zero_intervals']+=bool(b.good or b.bad)
    meter['advanced']+=a.stats['advanced_trigger']
    meter['immediate']+=a.stats['immediate']


def main(left=Same,right=Strong):
    meter=Counter()
    for rows,_ in cases(Random(222)):
        compare(rows,meter,left,right)
    rng=Random(4723)
    for _ in range(360):
        rows,_=random_case(rng)
        compare(rows,meter,left,right)
    compare(weighted([15,10,100,1]+[None]*18,discount=1),meter,left,right)
    v=[11,46,9,30,31] if left.birth_weight>1 else [12,52,10,33,35]
    compare(weighted(v),meter,left,right)
    assert meter['immediate']>0
    print('constants',left.kappa,left.alpha,left.h,left.birth_weight)
    print(dict(meter))
    print("PASS")


if __name__=='__main__':
    main()
    main(Weighted,RemoteWeighted)
    main(Atomic,RemoteAtomic)
