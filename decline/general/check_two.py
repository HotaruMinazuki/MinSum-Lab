"""Two-quote controller with hidden cheap current universes."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from decline.general.check_linear import (Two,test,deals,check_rows,set_dp,rectangle_dp,
                                          full_path,varied_path,members)


def main():
    rng=Random(84833)
    meter=Counter()
    for i in range(40):
        rows=deals(rng,3 if i%9 else 4,4+i%3,i%3)
        check_rows(rows)
        opt=set_dp(rows)
        other=rectangle_dp(rows)
        assert opt.cost==other.cost
        batches=[len(row)-s for s,row in zip([1]+list(map(len,rows)),rows)]
        choices=[opt.covers,other.covers,full_path(batches),varied_path(batches,rng)]
        test(batches,lambda t,x:rows[t][x],choices,meter,Core=Two)
    print('small exact references',dict(meter))
    for i in range(60):
        n=48 if i%4 else 100
        batches=[1<<b for b in range(n)]+[0]*15
        weights=[rng.choice((3,7,40,60,150,700,8000)) for _ in range(n)]
        discounted=[]
        previous=[]
        latest=-1
        for t in range(len(batches)):
            previous.append(latest)
            if i%3:
                deal=(t%9==6) if i%2 else rng.randrange(12)==0
            else:
                deal=False
            discounted.append(deal)
            if deal:
                latest=t
        def price(t,x):
            if discounted[t] and x==(1<<min(t+1,n))-1:
                return 0
            cutoff=max(previous[t],(t-8) if i%3==0 else -1)
            return sum(weights[b.bit_length()-1] for b in members(x)
                       if b.bit_length()-1>cutoff)
        sources=[full_path(batches),varied_path(batches,rng)]
        test(batches,price,sources,meter,errors=rng if i%2 else None,Core=Two)
    print('all',dict(meter))
    assert meter['peak_calls']==2 and meter['misses']>meter['positive_miss']>0
    assert meter['full_hits'] and meter['old_hits'] and meter['group_fallback']
    a=Q(13,8)
    H=Q(236,45)
    build=(1+Q(37,16)+2*a)*Q(14,11)+a*H*(69*Q(14,11)+18+Q(84,5))
    read=a*(16+80*H)+build/64
    noisy=read+build/64
    assert read<noisy<build<1054
    print('bounds',build,read,noisy)
    print('PASS')


if __name__=='__main__':
    main()
