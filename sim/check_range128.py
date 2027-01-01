"""Exact arithmetic for the explicit large-spread range in Section 7."""
from fractions import Fraction as Q


def check():
    assert __debug__, "enable assertions"
    # e <= 1+1+1/2+1/6 + (1/24)/(1-1/5) < 11/4
    ehi = Q(11,4)
    assert Q(8,3) + Q(1,24)*Q(5,4) < ehi
    assert ehi**19 < 127**4 and 127*Q(19,4)-126 > ehi**6

    L = 1024
    s = 0
    for j in range(4,129):
        b = (j-1).bit_length()
        m = 1+(j-1)*(16+2*b)
        Y = 24+b+2*(15+2*b+m)
        Z = ((s+17+5*b)*(j-2)+j-4)//(j-3)
        assert 2*(33*L*j*j)**(j-1) <= 2**m
        assert 9*L**2*j*(18*L*j*j*2**m)**2 <= 2**Y
        assert (100*L*j**5)**(j-2) <= 2**(Z*(j-3)-s*(j-2))
        s = 2+max(Y,Z)
    assert s == 35556
    assert Q(s,126) <= 19*Q(127,8)-16
    # Each estimate below uses its worst endpoint. Their extension to all
    # larger j follows from the inequalities given in the proof.
    k = 128
    assert 2*k <= 2**(k//16) and Q(2,k) < Q(1,16)
    assert 20+5*Q(k,16) < k-3 and Q(5,16)<1
    assert 3*(16+2*Q(k,16)) < 19*Q(k-1,8)-16 and Q(6,16)<Q(19,8)
    assert 22**7 > (2**14*Q(6,5))**2
    assert 2**(4*k-5) > (2**14*21)**10
    assert Q(1,100)+Q(2,11) < Q(5,26)
    assert Q(26,5)**8 > 2**19
    assert 6*Q(15,16)*Q(2,11)==Q(45,44)
    print("k >= 128, W <= 1024; S_128 =", s)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
