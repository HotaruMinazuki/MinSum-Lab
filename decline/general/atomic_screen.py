"""Deterministic General solver with one current price per normal atom.

Each canceled input can reserve kappa times its birth price even though
the screen itself requires only lambda times the birth price.
"""
from fractions import Fraction as Q

import audit
from elastic import Elastic


class Atomic(Elastic):
    atomic_screen=True
    birth_weight=Q(27,14)
    kappa=Q(9,4)
    h=Q(5,12)
    alpha=Q(1,5)
    cap=Q(15484,1000)


def bound(cls=Atomic):
    l,k,h,a=cls.birth_weight,cls.kappa,cls.h,cls.alpha
    A=2+a/h+h+a
    beta=(A+2+h)/(k-1)
    delta=beta-(l-1)*A
    gamma=(l-1)*beta-(1+k-l)*A
    buy=2*k*A+max(0,delta,delta+gamma)
    rent=A/a
    print('A, beta, delta, gamma',A,beta,delta,gamma)
    print('buy, rent',buy,rent,'max',float(max(buy,rent)))
    assert max(buy,rent)<cls.cap
    return buy,rent


if __name__=='__main__':
    assert bound()==(Q(216633,14000),Q(929,60))
    audit.CORE=Atomic
    audit.main()
