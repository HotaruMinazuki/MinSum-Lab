"""Exact event checks for the suffix-rent counterexample. No input arrays for large d."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q


def divceil(a,b):
    return -(-a//b)


@dataclass(frozen=True)
class Family:
    n: tuple[int,...]
    w: tuple[int,...]
    m: int
    H: int
    end: tuple[int,...]

    @property
    def small(self):
        return sum(a*b for a,b in zip(self.n,self.w))

    @property
    def offline(self):
        return 2*self.small+self.H+self.m*(self.m-1)//2+self.end[-1]+1


def family(d):
    k=16*d
    n=tuple(k**(d-j) for j in range(d))
    m=sum(n)+1
    H=32*n[0]**2
    w=(4*m,)+tuple(4*H//a for a in n[:-1])
    end=tuple(2*H//a for a in n)
    x=Family(n,w,m,H,end)
    assert 2*x.small<H and x.offline<3*H and m<=2*n[0]
    assert all(v>m for v in w)
    assert end[-1]<H and end[0]>2*m
    return x


def longest(x,latest):
    # All arrivals precede the large unit placed at date zero.
    now=used=0
    count=x.m
    build=x.small+x.H
    read=x.m*(x.m-1)//2
    top=x.H
    for j,(n,w,tmax) in enumerate(zip(x.n,x.w,x.end)):
        initial_age=n*(2*used+n+1)//2
        cost=top+n*w
        when=max(now+1,divceil(cost-initial_age+latest*now,n+latest))
        assert now<when<=tmax
        assert when>(x.end[j-1] if j else 0)
        assert initial_age+n*when+latest*(when-now)>=cost
        assert initial_age+n*(when-1)+latest*(when-now-1)<cost
        assert when+used+n>=w
        if n!=x.n[-1]:
            assert x.w[j+1]-when-x.m>x.m
        read+=(when-now)*count
        count-=n
        used+=n
        build+=cost
        top=cost
        now=when
    read+=(x.end[-1]-now+1)*count
    assert count==1 and build>=len(x.w)*x.H
    return build,read


def literal(x,latest,prefer_long):
    # Files hold pairs (price, left endpoint of service).
    ordered=[w for n,w in reversed(tuple(zip(x.n,x.w))) for _ in range(n)]
    files=[(w,i-len(ordered)) for i,w in enumerate(ordered)]+[(x.H,0)]
    now=0
    build=x.small+x.H
    read=x.m*(x.m-1)//2
    events=[]
    while len(files)>1:
        next_event=None
        charge,created=files[-1]
        born=latest*created
        for size in range(2,len(files)+1):
            weight,start=files[-size]
            charge+=weight
            born+=start
            earliest=divceil(charge+born,size-1+latest)
            assert earliest>now
            cand=(earliest,-size if prefer_long else size,charge)
            if next_event is None or cand<next_event:
                next_event=cand
        when,length,cost=next_event
        if when>x.end[-1]:
            break
        events.append(when)
        read+=(when-now)*len(files)
        build+=cost
        files[-abs(length):]=[(cost,when)]
        now=when
    read+=(x.end[-1]-now+1)*len(files)
    assert all(any(a<t<=b for t in events) for a,b in zip((0,)+x.end,x.end))
    return build,read,len(events)


def main():
    for d in (1,2,3,8,16,32,64,128):
        x=family(d)
        for latest in (0,1):
            b,r=longest(x,latest)
            ratio=Q(b+r,x.offline)
            assert ratio>Q(d,3)
            if d<=2:
                full=literal(x,latest,True)
                short=literal(x,latest,False)
                assert full[:2]==(b,r)
                assert short[2]>=d
            print('depth',d,'include-last',latest,'length-bits',x.m.bit_length(),
                  'ratio-vs-witness',round(float(ratio),5),flush=True)
    print("PASS")


if __name__=='__main__':
    main()
