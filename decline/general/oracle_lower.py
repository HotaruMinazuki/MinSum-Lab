"""Value-oracle lower bound for subadditive time-monotone prices without R2."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from sim.setopt import evaluate,rectangle_dp,set_dp


def oracle(n,hidden,s):
    if not s:
        return 0
    old=(1<<n)-1
    return 1 if s&~old and s&old==hidden else n*n


def rows(n,m,hidden):
    return [tuple(oracle(n,hidden,s) for s in range(1<<(n+t))) for t in range(m+1)]


def witness(n,m,h):
    old=(1<<n)-1
    path=[(old,)]
    for t in range(1,m+1):
        path.append((old,h|(((1<<t)-1)<<n)))
    return path


def properties(n,m,h):
    old=(1<<n)-1
    table=rows(n,m,h)
    for u,row in enumerate(table):
        assert not u or tuple(row[:len(table[u-1])])==table[u-1]
        for i,a in enumerate(row):
            for j in range(i):
                assert row[i|j]<=a+row[j]
    # R2 fails on a proper subset at the very first new insertion.
    small=h|(1<<n)
    assert small!=len(table[1])-1
    assert table[1][small]<table[1][small&~old]
    opt=n*n+1+3*m
    assert evaluate(table,witness(n,m,h)).cost==opt
    if n+m<=5:
        assert rectangle_dp(table).cost==opt
    if n+m<=3:
        assert set_dp(table).cost==opt
    return sum(len(r)*(len(r)-1)//2 for r in table)


def probe(n,m,h,budget):
    """Test with value queries and even learn from failed paid attempts."""
    L=(1<<n)-2
    full=(1<<n)-1
    candidate=1
    found=0
    queries=0
    for _ in range(min(budget,L)):
        queries+=1
        if oracle(n,h,candidate|(1<<n))==1:
            found=candidate
            break
        candidate+=1
    path=[(full,)]
    for t in range(1,m+1):
        guess=found or candidate
        mask=guess|(((1<<t)-1)<<n)
        path.append((full,mask))
        if oracle(n,h,mask)==1:
            found=guess
        else:
            candidate+=1
        assert candidate<=L or found
    fee=evaluate(rows(n,m,h),path).cost
    attempts=min(h,budget+m,L)
    assert attempts<=queries+1+Q(fee,n*n)
    assert found or fee>=(m+1)*n*n
    return queries,fee,bool(found),attempts


def verify_mixture(n,m,budget):
    L=(1<<n)-2
    M=n*n
    results=[probe(n,m,h,budget) for h in range(1,L+1)]
    q,fee,p,tests=(Q(sum(z),L) for z in zip(*results))
    d=min(L,budget+m)
    assert p==Q(d,L)
    assert tests==Q(d*(d+1)+2*(L-d)*d,2*L)
    assert 2*tests>=L*p
    assert q>=L*p/2-1-fee/M
    assert p>=1-fee/((m+1)*M)
    assert fee>=(m+1)*M*(L-2*q-2)/(L+2*(m+1))
    return q,fee,p


def main():
    checked=pairs=0
    for n,m in [(2,1),(2,2),(3,1),(3,2),(4,3),(5,3)]:
        for h in range(1,(1<<n)-1):
            pairs+=properties(n,m,h)
            checked+=1
    print('histories, unordered union pairs',checked,pairs)
    mixes=0
    for n in range(2,7):
        for m in range(1,4):
            for budget in range((1<<n)-1):
                verify_mixture(n,m,budget)
                mixes+=1
    print('uniform hidden-set mixtures',mixes)
    for n in (8,16,32,64,128):
        # Symbolic lower bound only; these use no dense table.
        m=n
        L=(1<<n)-2
        M=n*n
        q=n*n
        ratio=Q((m+1)*M*(L-2*q-2),(L+2*(m+1))*(M+1+3*m))
        print('old',n,'new',m,'query budget',q,'ratio lower bound',float(ratio))
    print('PASS')


if __name__=='__main__':
    main()
