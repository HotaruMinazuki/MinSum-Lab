"""Finite checks for the two lightest-first one-step impossibility families.

Scale all displayed prices to integers. Toy enumeration explores every legal
choice (not every implementation tie identity); symmetry collapses states.
The large traces use a maximally spending one-step policy plus direct checks.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from itertools import accumulate
from math import inf


def tight(n):
    """Static one-step c=1. Tiny=1, medium=2n, large=4n."""
    h=2*n
    states={()}
    for q,limit in [(1,1),(h,h),(2*h,3*h)]*n+[(1,n+1)]:
        nxt=set()
        for xs in states:
            for i,total in enumerate(accumulate(xs,initial=q)):
                if total>limit:
                    break
                nxt.add(tuple(sorted((*xs[i:],total))))
        states=nxt
    assert min(map(len,states))==2*n+1
    return len(states),Fraction(min(map(len,states)),n+1)


def falling(n,c, *, exhaustive=True):
    """Adversary with small things worth 1 and targets worth h=c+1.

    A file has shape (number of small records, number of targets).
    Exhaustion includes all ties between files of different compositions.
    """
    assert c>=1 and n>=2
    h=c+1
    small=(2*n-1)*c*h+1

    def advance(states,new,cap):
        key=lambda pair:pair[0]+h*pair[1]
        out=set()
        for state in states:
            # To preserve arbitrary tie-breaking, group equal-cost items.
            # In this family any tie is among all-tiny files or among files
            # that cannot be chosen because they include a target.
            ordered=sorted(state,key=key)
            a,b=new
            if exhaustive:
                out.add(tuple(sorted((*ordered,new))))
            for index,(p,q) in enumerate(ordered):
                if a+p+h*(b+q)>cap:
                    if not exhaustive:
                        out.add(tuple(sorted((*ordered[index:],(a,b)))))
                    break
                assert q==0
                a+=p
                b+=q
                if exhaustive:
                    out.add(tuple(sorted((*ordered[index+1:],(a,b)))))
            else:
                if not exhaustive:
                    out.add(((a,b),))
        return out

    states={()}
    for _ in range(small):
        states=advance(states,(1,0),c)
    assert all(a<=c and b==0 for state in states for a,b in state)
    initial_states=len(states)
    for i in range(n):
        cap=c*h*(1 if i<n-1 else n)
        states=advance(states,(0,1),cap)
        assert all(sum(b for _,b in state)==i+1 and all(b<=1 for _,b in state)
                   for state in states)
    # All small weights fall to zero. One zero-price merge suffices for all
    # zero-only files. A positive-price file cannot be touched at zero price.
    sizes={sum(b>0 for _,b in state)+int(any(b==0 for _,b in state))
           for state in states}
    assert min(sizes)>=n
    return small,initial_states,len(states),min(sizes),Fraction(min(sizes),2)


def main():
    for n in (2,3,4,8,16,32):
        print("Static",n,*tight(n),flush=True)
    for n,c in ((2,1),(4,1),(3,2),(5,2),(2,3),(3,3)):
        print("Dynamic all",n,c,*falling(n,c),flush=True)
    for n,c in ((25,3),(40,5),(64,7)):
        print("Dynamic direct",n,c,*falling(n,c,exhaustive=False),flush=True)
    print("PASS")


if __name__=="__main__":
    main()
