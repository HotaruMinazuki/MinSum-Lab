"""Exact arithmetic for the unrestricted deterministic and randomized bounds."""
from fractions import Fraction as F
from math import factorial
import json


def sustained(x):
    assert F(1,2)<x and 2*x*x<1
    a = 2*x/(1+x)
    assert 0 < a < 1 and (1-a)*(-2*x)+a*(1-x)==0
    d = F(0)
    j = 0
    while a*d <= 2*x-1:
        v = (2*x-a*d)/(1+a*d)
        nxt = (1-2*x*x+2*x*d)/(1+a*d)
        assert v > 0 and 1-x*v == nxt
        stop = 1+(1-x)*v
        repeat = -x+(1-x)*v+d*(1+v)
        assert (1-a)*stop+a*repeat == nxt
        assert nxt-d >= (1-2*x*x)/(2*x)
        d = nxt
        j += 1
    delta = 1-2*x+a*d
    assert delta > 0
    W = 1+(6*(1+x)+3*j)//min(3*(1-x),2*delta)
    assert 3*(1-x)*W > 6*(1+x)
    for i in (2,3):
        stop = (3*i-2)-(1+x)*(2*i-2)
        repeat = (3*i-2)-(1+x)*(2*i-1)+i*d
        assert (1-a)*stop+a*repeat == i*delta
        assert i*delta*W > 6*(1+x)+3*j
    return dict(forced_ratio=str(1+x), continuations=j, first_weight=W)


def geometric_gaps():
    r,u,v,d = F(107,200),F(12,25),F(8,25),F(9,50)
    def bounds(z):
        low = sum((-z)**j/factorial(j) for j in range(10))
        high = low+z**10/factorial(10)
        assert 0 < low < high < 1
        # p lower, p upper, b upper, g lower
        return 1-high,1-low,1-(1+z)*low,r-1+(1+z-r)*low
    pu,pU,bu,gu = bounds(u)
    pv,pV,bv,gv = bounds(v)
    pd,pD,bd,gd = bounds(d)
    assert gu > 0 and gv > 0 and bd > 0 and pd > 0
    saving = (gu+r*pd*gv-pV*bd)/(1+r*pU+r*r*pV*pD)
    certified = (1+r)/(1+r*r-r*saving)
    assert 0 < saving < 1 and certified > F(12467,10000)
    return dict(r=str(r),u=str(u),v=str(v),d=str(d),saving_lower=str(saving),
                certified_lower=str(certified),approximate=float(certified))


def force(x):
    B = [F(0), F(1)]
    while True:
        i = len(B)
        b = (x*(2*B[-1]-B[-2])-sum(B[:-2]))/(1-x)
        if b <= B[-1]:
            b = B[-1] * (1 + 1/x) / 2
        B.append(b)
        assert B[-1] > B[-2]
        u = B[-2]-B[-3]
        online = 2*B[-1]+sum(B[:-2])+2*u
        opt1 = B[-1]+B[-2]+u
        opt2 = B[-1]+B[-3]+2*u
        assert opt1 == opt2 and online >= (1+x)*opt1
        if sum(B[:-1]) >= x*B[-1]:
            return B[1:]


def stationary():
    def deriv(t):
        return 2*t**4-6*t**3+3*t**2-4*t+3
    a, b = F(2), F(3)
    for _ in range(80):
        t = (a+b)/2
        if deriv(t) < 0:
            a = t
        else:
            b = t
    # Numerator and denominator of the objective increase on [2,3].
    assert deriv(a) < 0 < deriv(b)
    lo = 1+(a**3-a*a+1)/(b**3+b*b-3*b+1)
    hi = 1+(b**3-b*b+1)/(a**3+a*a-3*a+1)
    assert F(1673744049,10**9) < lo <= hi < F(1673744050,10**9)
    return float(lo), float(hi)


def branches(r, n=12):
    a = 1-r
    assert 0 < a <= r and r*r-4*r+2 <= 0
    def positive(x):
        return max(x,F(0))
    def excess(v):
        return a*v/r+positive(a*(1+v)-r)-v
    assert excess(F(0)) == 0 and excess(r/a) <= 0
    z = [r]+[a*r**(j-1) for j in range(1, n+2)]
    s = [r**j for j in range(n+2)]
    for mask in range(1, 1 << n):
        ages = [j for j in range(n) if mask & (1 << j)]
        item_fee = sum(a*s[j] for j in ages)
        assert sum(z[j] for j in ages) <= r + item_fee
        old = sum((s[j] for j in ages if j), F(0))
        # Branches k >= 2 have zero excess by the geometric series.
        extra = sum(positive(sum(z[j+k] for j in ages)-r) for k in range(3))
        assert extra <= old and excess(old) <= 0
    delta5 = r*sum((-1)**(j+1)*a**j/(factorial(j)*(1-r**j)) for j in range(1,6))
    ratio = (2+r)/(1+r+delta5)
    assert ratio > F(12294,10000)
    return dict(components_checked=2**n-1, r=str(r), delta5=str(delta5),
                certified_lower=str(ratio), approximate=float(ratio))


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    seq = force(F(2,3))
    assert list(map(int,seq)) == [1,4,14,45,137,401,1138,3147,8506,22510,
                                  58367,148269,368633,895184]
    assert all(z.denominator == 1 for z in seq)
    print(json.dumps(dict(
        deterministic=[sustained(x) for x in (F(7,10),F(707,1000),F(7071,10000),
                                                F(707106781,1000000000))],
        one_tail_bracket_rounded=stationary(),
        weights_5_over_3=[int(z)-int(y) for z,y in zip(seq,[0]+seq)],
        length_1673_over_1000=len(force(F(673,1000))),
        length_16737_over_10000=len(force(F(6737,10000))),
        randomized_single_gap=branches(F(293,500)),
        randomized=geometric_gaps()), indent=2))


if __name__ == "__main__":
    main()
