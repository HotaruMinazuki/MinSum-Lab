"""Rational bounds for the constants in FINITE_SPREAD.md."""
from fractions import Fraction as F


def check():
    lo,hi = F("0.75326"),F("0.75327")
    p2,p3 = 2-2/(1+lo),2-3/(1+lo)
    a,b,c = F("0.94"),F("1.01"),F("5.14")
    limit = F("0.001")
    mass, total = F("0.814")-2*b*limit,F("2.93")-2*c*limit
    slopes = [
        c*lo-a-b,
        -b*(1-lo)+a*(1+lo)+p3*(1+mass),
        -b*(2-lo)+a*(1+lo)-(b-a)/(3*lo)+p2*(1+mass),
        -c*(1-lo)+b*lo-a+p2*(1+total)]
    assert min(slopes) > F("1.9")
    assert F("3.94")**1000 < F("1.9")**2137
    assert F(".395")-a*limit > F(".39")
    assert F(".814")-b*limit-F(".397") > F(".39")
    assert F("2.93")-c*limit-F(".816") > F(".39")
    assert 1-F(".816")-limit*F("3.94")/(1+lo) > F(".17")
    assert 1-hi*F(".397") > limit and 1-hi*F(".816") > limit
    x = F("0.7")
    assert F(3,7) < 3*x/4
    assert F("1.3")*F(3,7)/4+F(1,16) < 2*x-1
    assert 15*(20+7) <= 420 and F(420,400)/(1+x) < x
    print("derivative lower bounds, truncated to six decimal places:",
          [int(k*10**6) for k in slopes], "millionths")
    print("growth exponent < 2.137, large-W saving >= 1/(400 W)")


if __name__ == "__main__":
    check()
