"""Property tests and independent unrestricted OPT / dual checks."""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from decline.lightest.transfer import Transfer,Lightest,bits,union
from sim.verify import verify_dual
from sim.model import run,frames
from sim.exact import opt_cost
from credit.whole import Whole

MODES = ("budget","count","global")


@lru_cache(None)
def covers(n):
    masks = range(1,1<<n)
    return tuple(tuple(i for i in masks if flags & (1<<(i-1)))
                 for flags in range(1<<len(masks))
                 if union(i for i in masks if flags & (1<<(i-1))) == (1<<n)-1)


def exhaustive_reference(meter):
    """All arbitrary overlap paths on three successive births, varying prices."""
    for values in product((0,1,3),repeat=3):
        amounts = tuple(sum(values[b.bit_length()-1] for b in bits(m)) for m in range(8))
        for path in product(covers(1),covers(2),covers(3)):
            for mode in MODES:
                tr = Transfer(mode,audit=True)
                for t,ref in enumerate(path):
                    tr.next(1<<t,ref,amounts.__getitem__)
                    meter["arbitrary_steps"] += 1
            meter["arbitrary_paths"] += 1


def check(xs,meter, *, cross=False):
    policies = [Lightest(mode,audit=True) for mode in MODES]
    traces = []
    opt = opt_cost(xs)
    for policy in policies:
        a = policy.transfer
        result = run(xs,policy,lift=False)
        traces.append(result)
        source = policy.reference
        assert (a.build,a.read)==(result.build,result.read)
        assert (source.build,source.read)==(a.ref_build,a.ref_read)
        dual = source.dual()
        proof = verify_dual(xs,dual)
        assert proof.feasible and proof.value <= opt
        bound = 9 if a.mode=="count" else 6
        if a.mode == "count":
            assert a.read <= a.ref_read and a.build <= 2*a.ref_build
        else:
            assert a.read <= 2*a.ref_read
            assert a.build <= a.ref_build+(a.first if a.mode=="global" else 0)
        assert opt <= result.cost <= bound*proof.value, (a.mode,xs,result,proof)
        meter["verified_lf_steps"] += a.checks
        meter["idle_merges"] += a.idle_merges
        meter["global_exclusions"] += a.global_exclusions
        if opt:
            relative = F(result.cost)/opt
            meter[a.mode+"_peak"] = max(meter[a.mode+"_peak"],relative)
        if source.skipped:
            meter["jumped"] += 1
    if cross:
        other = Whole()
        other.left = True
        prior = ()
        from decline.lightest.static_reference import StaticWhole
        own = StaticWhole(audit=True)
        for frame in frames(xs):
            actual = own.step(frame.t,frame.batch,prior,frame.weight)
            expected = other.next(frame.sizes)
            assert frozenset(frozenset(b.bit_length()-1 for b in bits(f)) for f in actual)==expected
            prior = actual
        meter['independent_schedule'] += 1
    meter["sequences"] += 1


def random_case(rng):
    xs = []
    for t in range(rng.randrange(2,17)):
        v = rng.random()
        if v<.28:
            xs.append(None)
        elif v<.41:
            xs.append(0)
        else:
            xs.append(tuple(F(rng.randrange(1,23), rng.choice((1,2,5,7)))
                            for _ in range(1+int(v>.9))))
    return xs


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seed',type=int,default=71315)
    parser.add_argument('--depth',type=int,default=4)
    parser.add_argument('--random',type=int,default=650)
    parser.add_argument('--skip-arbitrary',action="store_true")
    args = parser.parse_args()
    assert __debug__
    rng = Random(args.seed)
    meter = Counter()
    print("Settings",vars(args))
    if not args.skip_arbitrary:
        exhaustive_reference(meter)
    print("Reference paths",dict(meter))
    for i,xs in enumerate(product((None,0,F(1,3),1,3,9),repeat=args.depth)):
        check(xs,meter,cross=i%11==0)
    print("After enumeration",dict(meter))
    for i in range(args.random):
        xs = random_case(rng)
        try:
            check(xs,meter,cross=i%9==0)
        except Exception:
            print("Failing case", i,xs)
            raise
    for xs in [[],[0,0,0,0],[10**40,None,1,2,None],[F(1,10**150)]*5,
               [1, F(1,10**100),0,None,0],[3,3,None,0,7,1,0,None,10,None],
               [3,None,3,9],[20]+[None]*12+[8,8,18]+[None]*25]:
        check(xs,meter)
    print('Checks',dict(meter))
    print('PASS')


if __name__=="__main__":
    main()

