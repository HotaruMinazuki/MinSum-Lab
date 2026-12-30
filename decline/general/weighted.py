"""Exact cross-audit of the birth-weighted joint screening rule."""
from fractions import Fraction as Q

import audit
from elastic import Elastic


class Weighted(Elastic):
    birth_weight=Q(13,8)
    kappa=Q(19,9)
    h=Q(2,5)
    alpha=Q(5,26)
    cap=Q(15986,1000)


def bound(cls):
    l,k,h,a=cls.birth_weight,cls.kappa,cls.h,cls.alpha
    A=2+a/h+h+a
    beta=(A+2+h)/(k-1)
    delta=beta-(l-1)*A
    gamma=(l-1)*beta-A
    buy=2*k*A+max(0,delta,delta+gamma)
    rent=A/a
    print('A, beta, delta, gamma',A,beta,delta,gamma)
    print('buy, rent',buy,rent,'max',float(max(buy,rent)))
    assert max(buy,rent)<cls.cap
    return buy,rent


if __name__=='__main__':
    assert bound(Weighted)==(Q(2992549,187200),Q(799,50))
    audit.CORE=Weighted
    audit.main()
