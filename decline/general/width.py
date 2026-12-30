"""Finite sanity checks for WIDTH.md, including the two offline schedules."""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from random import Random
from pathlib import Path
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bounds.schedules import occurrences,validate


@dataclass(frozen=True)
class Instance:
    """A tiny realization. Do not expand the symbolic asymptotic parameters."""
    k: int
    n: int

    @property
    def m(self):
        return 1+self.k*(1+self.n)

    @property
    def M(self):
        return self.k*self.n

    def first(self,j):
        return 1+j*(1+self.n)

    def data(self,j):
        return ((1<<self.n)-1)<<(self.first(j)+1)

    @property
    def separators(self):
        return sum(1<<self.first(j) for j in range(self.k))

    def price(self,x,hard=None):
        """Integer cost in units 1/k."""
        if x&1:
            return self.k*self.M
        if x&self.separators:
            return self.k*self.n
        counts=[(self.data(j)&x).bit_count() for j in range(self.k)]
        return sum(v if j==hard else min(v,self.k) for j,v in enumerate(counts))

    def reference(self,hard=None):
        closed=local=0
        result=[frozenset({1})]
        for j in range(self.k):
            local|=1<<self.first(j)
            base={1,local}
            if closed:
                base.add(closed)
            result.append(frozenset(base))
            stack=[]
            for i in range(1,self.n+1):
                fresh=1<<(self.first(j)+i)
                if j==hard:
                    count=(i&-i).bit_length()-1
                    for _ in range(count):
                        fresh|=stack.pop()
                elif stack:
                    fresh|=stack.pop()
                stack.append(fresh)
                result.append(frozenset(base.union(stack)))
            closed|=self.data(j)
        validate([1<<t for t in range(self.m)],result)
        total=sum(map(len,result))+sum(Q(self.price(x,hard),self.k)
                                        for _,_,x in occurrences(result))
        return result,total


def price_axioms(x):
    checks=0
    size=1<<x.m
    common=[x.price(i) for i in range(size)]
    for hard in (None,*range(x.k)):
        costs=[x.price(i,hard) for i in range(size)]
        assert costs[0]==0
        for i in range(size):
            if hard is not None:
                distinct=(not i&(1|x.separators) and (i&x.data(hard)).bit_count()>x.k)
                assert (common[i]!=costs[i])==distinct
            # Diminishing marginal returns, adding one record at a time.
            outside=[1<<b for b in range(x.m) if not i&(1<<b)]
            for r,p in enumerate(outside):
                assert costs[i]<=costs[i|p]
                for q in outside[r+1:]:
                    assert costs[i|p]+costs[i|q]>=costs[i]+costs[i|p|q]
                    checks+=1
    return checks


def codes(x,path):
    prob=Q(1,x.k**2)
    fullreads=0
    for j in range(x.k):
        start=x.first(j)+1
        life=list(occurrences(path[:start+x.n]))
        terms=[]
        R=H=0
        for t in range(start,start+x.n):
            A={e for e,(a,b,_) in enumerate(life) if a<=t-1<=b}
            B={e for e,(_,_,s) in enumerate(life) if s&(1<<t)}
            assert not A&B and all(A&old for old,_ in terms)
            R+=len(A)
            H+=len(B)
            terms.append((B,prob**len(A)*(1-prob)**len(B)))
        assert sum(p for _,p in terms)<=1
        assert H==sum((x.data(j)&s).bit_count() for _,_,s in life)
        assert H<=sum(x.price(s,j) for _,_,s in life)
        fullreads+=R
    assert fullreads<=sum(map(len,path))


def symbolic():
    # The proof handles the exponentially long instance symbolically.
    for c in (1,2,3,8,64,100,1024,10000):
        r=9
        while (1<<r)<2*(1+48*c*r):
            r+=1
        k=1<<r
        assert k>256 and 16*c*r>2*64*c
        assert k>=2*(1+48*c*r)
        print('C',c,'k',k,'log2(n)',48*c*r)
    assert 1-Q(9,16)-Q(10,64)==Q(9,32)
    assert (Q(9,32)-Q(1,8))/(1-Q(1,8))==Q(5,28)
    for k in (2,4,8,16,32,64,128):
        q=k*k
        assert 4*(q-1)**q>=q**q


@dataclass(frozen=True)
class Mixed:
    """Section 6. Costs returned in units 1/(k*r)."""
    r: int
    n: int
    h: int

    @property
    def k(self):
        return 1<<self.r

    @property
    def m(self):
        return self.h*(self.n+1)

    def first(self,j):
        return j*(self.n+1)

    @property
    def separators(self):
        return sum(1<<self.first(j) for j in range(self.h))

    def data(self,j):
        return ((1<<self.n)-1)<<(self.first(j)+1)

    def price(self,x,bits):
        capacity=self.k*self.n
        if x&self.separators:
            return capacity
        counts=[(self.data(j)&x).bit_count() for j in range(self.h)]
        value=sum(v if (bits>>j)&1 else min(self.k,v) for j,v in enumerate(counts))
        return min(capacity,value)

    def reference(self,bits):
        path=[]
        for j in range(self.h):
            base=(1<<(self.first(j)+1))-1
            path.append(frozenset({base}))
            file=[]
            for k in range(1,self.n+1):
                item=1<<(self.first(j)+k)
                if (bits>>j)&1:
                    for _ in range((k&-k).bit_length()-1):
                        item|=file.pop()
                elif file:
                    item|=file.pop()
                file.append(item)
                path.append(frozenset({base,*file}))
        return path


def segments(x,bits,path):
    """Build the unanchored occurrence pairs anew in each segment."""
    validate([1<<i for i in range(x.m)],path)
    cuts=set()
    Z=x.k*x.r*sum(map(len,path))
    for a,_,f in occurrences(path):
        if f&x.separators:
            cuts.add(a)
        Z+=x.price(f,bits)
    p=Q(1,x.k*x.r**4)
    reads=hard=groups=0
    per=[]
    for j in range(x.h):
        first=x.first(j)+1
        end=first+x.n
        unanchored=[v for v in occurrences(path[:end]) if not v[2]&x.separators]
        terms=[]
        W=0
        for i in range(first,end):
            A={q for q,(a,b,_) in enumerate(unanchored) if a<=i-1<=b}
            B={q for q,(_,_,s) in enumerate(unanchored) if s&(1<<i)}
            assert not A&B and all(A&old for old,_ in terms)
            reads+=len(A)
            W+=len(B)
            terms.append((B,p**len(A)*(1-p)**len(B)))
            if i in cuts or i+1==end:
                assert sum(term for _,term in terms)<=1
                terms=[]
                groups+=1
        per.append(W)
        if (bits>>j)&1:
            hard+=W
    assert groups*x.n*x.k<=x.h*x.n*x.k+Z
    assert reads+x.h*x.n<=sum(map(len,path))
    assert hard<=Z
    return groups,per


def experiment(x,bits,seed):
    """A deterministic policy given the private seed. The oracle alone
    determines the future decisions. No prices of actual outputs are read.
    """
    rng=Random(seed)
    memory=0
    written=[]
    seen=0
    for i in range(x.m):
        full=(1<<(i+1))-1
        j=i//(x.n+1)
        ask=(rng.randrange(1,1<<(i+1))^memory)&full&~x.separators
        if rng.randrange(6)==0:
            ask=full&~x.separators
        if ask:
            if (ask&x.data(j)).bit_count()>x.k:
                seen|=1<<j
            memory+=x.price(ask,bits)
        else:
            memory+=1
        prior=written[-1] if written else frozenset()
        new=1<<i
        if memory%5==0:
            files={full}
        elif memory%3==0:
            files={1|(1<<i),*prior}
        else:
            files={new,*prior}
        if rng.randrange(4)==0:
            files.add((rng.randrange(1,1<<(i+1))|new)&full)
        written.append(frozenset(files))
    return written,seen


def mixed_checks():
    total=traces=coupled=missed=0
    for x in (Mixed(1,3,3),Mixed(2,5,2),Mixed(2,7,4)):
        for bits in range(1<<x.h):
            if x.m<=12:
                costs=[x.price(i,bits) for i in range(1<<x.m)]
                for i,c in enumerate(costs):
                    outside=[1<<b for b in range(x.m) if not i&(1<<b)]
                    for j,p in enumerate(outside):
                        assert c<=costs[i|p]
                        for q in outside[j+1:]:
                            assert costs[i|p]+costs[i|q]>=c+costs[i|p|q]
            total+=segments(x,bits,x.reference(bits))[0]
            traces+=1
            for seed in range(10):
                path,seen=experiment(x,bits,seed)
                count,per=segments(x,bits,path)
                total+=count
                traces+=1
                for j in range(x.h):
                    alt,other=experiment(x,bits^(1<<j),seed)
                    assert not (seen^other)&(1<<j)
                    if not seen&(1<<j):
                        stop=x.first(j+1)
                        assert alt[:stop]==path[:stop]
                        assert segments(x,bits^(1<<j),alt)[1][j]==per[j]
                        missed+=1
                    coupled+=1
    print('mixed schedules',traces,'segment codes',total,'couplings',coupled,
          'no revealing quote',missed)


def main():
    symbolic()
    count=paths=blocks=0
    for k,n in ((2,3),(2,4),(3,3),(3,4),(4,12),(8,32)):
        x=Instance(k,n)
        if x.m<=13:
            count+=price_axioms(x)
        for hard in (None,*range(k)):
            path,cost=x.reference(hard)
            assert cost<=9*x.M+2*n*n.bit_length()
            if n>=8:
                assert cost<=9*x.M
            codes(x,path)
            paths+=1
            blocks+=k
    print('marginal comparisons',count,'reference schedules',paths,'block codes',blocks)
    mixed_checks()
    print('PASS')


if __name__=='__main__':
    main()
