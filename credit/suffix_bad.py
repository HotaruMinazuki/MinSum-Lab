"""Small adverse instances on timed suffix closure.
Static, integer weights, left boundary simultaneity. No merge in the
certified bad cases is an invisible mid-step transient.
"""
from __future__ import annotations
from dataclasses import dataclass
from argparse import ArgumentParser


@dataclass(frozen=True)
class Run:
    first: int
    end: int
    mass: int


def challenge(d):
    k=6*d
    h=8*k**d
    clock=added=paid=read=merges=leaves=0
    live=[]
    def issue(w,level=None,left=None):
        nonlocal clock,added,paid,read,merges
        if w:
            assert all(x.end>clock for x in live)
            live.append(Run(clock,clock+w,w))
            added+=w
            paid+=w
        else:
            due=[i for i,r in enumerate(live) if r.end<=clock]
            assert len(due)==1 and live[due[0]].mass==2
            i=min(due)
            while True:
                start=max([clock]+[r.end for r in live[i:]])
                crossed=next((j for j,r in enumerate(live[:i]) if r.end<=start),None)
                if crossed is None:
                    break
                i=crossed
            sources=live[i:]
            assert len(sources)==k+2 and sources[0].first==left
            assert start==(k+3)**(level-1)*h
            amount=sum(r.mass for r in sources)
            end=start+amount
            assert start<end<=(k+3)**level*h
            assert amount>=k**level*h//2
            live[i:]=[Run(left,end,amount)]
            paid+=amount
            merges+=1
        read+=len(live)
        clock+=1
    def emit(i):
        nonlocal leaves
        if not i:
            leaves+=1
            issue(h-clock)
            return
        left=clock
        for _ in range(k):
            emit(i-1)
        issue(2)
        issue((k+3)**(i-1)*h-clock)
        issue(0,i,left)
    emit(d)
    assert leaves==k**d and clock<=2*leaves and added<=2*leaves*h
    assert len(live)==1
    # All inputs separate, no extra nonempty files for empty steps.
    batches=leaves+2*merges
    comparison=added+clock*batches
    assert 6*paid>=(d+1)*comparison
    return dict(depth=d,k=k,steps=clock,leaves=leaves,merges=merges,
                writes=paid,read=read,upper_opt=comparison,
                measured_lower_ratio=round((paid+read)/comparison,5))


if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('--depth',type=int,default=3)
    for level in range(1,args.parse_args().depth+1):
        print(challenge(level))

