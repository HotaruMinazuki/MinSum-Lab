"""Exhaust every possible maximum-sample-lifetime vector of length <= 8."""
from itertools import product


def check(d):
    n=len(d)-1
    f=[0]*(n+1)
    for s in range(n,0,-1):
        if d[s]==n:
            f[s]=n
        else:
            hi=max(f[s+1:d[s]+2])
            f[s]=next(j-1 for j in range(s+1,d[s]+2) if f[j]==hi)
    stack=[]
    writes=[set() for _ in range(n+1)]
    for i in range(1,n+1):
        assert i<=f[i]<=d[i]
        assert all(f[j]<=f[i] for j in range(i+1,f[i]+1))
        if d[i]<n:
            assert f[f[i]+1]>=d[i]+1
        piece={i}
        while stack and stack[-1][1]<i:
            piece|=stack.pop()[0]
        assert all(stop>=i for _,stop in stack)
        stack.append((piece,f[i]))
        assert len(stack)<=sum(stop>=i for stop in d[1:i+1])
        assert piece==set(range(min(piece),i+1))
        assert piece=={b for b in range(1,i+1) if all(k<i for k in f[b:i])}
        writes[i]=piece
    tested=0
    charged=0
    for s in range(1,n+1):
        old=set(range(1,s+1))
        for j in range(s,d[s]+1):
            # A whole component may contain any subset of these records.
            # Union all its potential paid contacts, not a single record.
            marks={i for i in range(s+1,min(n,j+1)+1) if writes[i]&old}
            assert marks<={f[s]+1}
            tested+=1
            charged+=bool(marks)
    return tested,charged


def main():
    vectors=lifetimes=marks=0
    for n in range(1,9):
        for row in product(*(range(i,n+1) for i in range(1,n+1))):
            a,b=check((0,)+row)
            vectors+=1
            lifetimes+=a
            marks+=b
    print('vectors',vectors,'candidate sample lifetimes',lifetimes,
          'with one contact',marks)
    print('PASS')


if __name__=='__main__':
    main()
