"""Public import, small exact offline references and input validation."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from decline.general import Fast,Natural,run_tables
from decline.general.audit import close
from sim.model import run
from sim.setopt import set_dp,rectangle_dp,evaluate


def sequences():
    yield []
    yield [(0,)]*3
    yield [(0,2),(0,2,3,4),(0,2,2,2),(0,1,2,2,2,2,2,3)]
    for x,y,z in product((0,Q(1,13),1,45),repeat=3):
        yield [(0,x),(0,x,y,x+y),(0,x,y,x+y,z,x+z,y+z,x+y+z)]
    rng=Random(2211)
    for _ in range(90):
        old=(0,)
        rows=[]
        for n in (1,2,2,3,3):
            raw=list(old)
            while len(raw)<1<<n:
                raw.append(rng.randrange(1,80))
            j=rng.randrange(1,1<<n)
            raw[j]=rng.randrange(raw[j]+1)
            old=close(raw)
            rows.append(old)
        yield rows


def main():
    total=0
    best=Q()
    for rows in sequences():
        opt=set_dp(rows)
        alternate=rectangle_dp(rows)
        assert opt.cost==alternate.cost
        answer=run_tables(iter(rows))
        assert answer==evaluate(rows,answer.covers)
        compressed=run_tables(rows,keep=False)
        assert not compressed.covers and answer.cost==compressed.cost
        assert compressed.steps==len(rows) and compressed.builds==answer.builds
        reference=Natural(check=True)
        for row in rows:
            reference.advance(row)
        assert reference.trace()==answer
        assert answer.cost<=Fast.cap*opt.cost
        if opt.cost:
            best=max(best,Q(answer.cost,opt.cost))
        total+=1
    for rows in ([(0,1),(0,2)],[(0,1,1,3)],[(0,1,1)]):
        try:
            run_tables(rows)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid input was accepted')
    stream=[3,1,None,(7,12),None,None]
    assert run(stream,Fast())==run(stream,Natural())
    print('two offline solvers',total,'max observed',best,float(best))
    print('invalid rows rejected 3, streaming adapter matched')
    print('PASS')


if __name__=='__main__':
    main()
