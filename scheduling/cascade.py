"""Whole-file scheduler with renewable mature-file reservations."""
from fractions import Fraction as Q
from escrow import Escrow


class Cascade(Escrow):
    t = Q(9,8)
    alpha = Q(711,500)
    ratio = 2+t+alpha
    k = Q(71,20)

    def check_mark(self,D,L,z):
        assert 0<L<=Q(3,20)*D and z>=self.k*L

    def hold_front(self,D,L,Z,p,b,x):
        if Z is None:
            return False
        z = Z.mass
        return z>=x and D+L+p+x<=z+self.t*x+self.alpha*(p+b)


def run(data,dynamic=False):
    a = Cascade(dynamic)
    step = a.next_row if dynamic else a.next
    return a,[step(b) for b in data]
