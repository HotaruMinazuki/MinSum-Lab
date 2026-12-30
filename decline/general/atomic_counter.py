"""Reproduce why the extra post-cancellation reserve needs atomwise bills.

The old file-level rule remains correct with its own smaller reserve.
Run from this directory with python -B atomic_counter.py.
"""
from collections import Counter
from fractions import Fraction as Q

import audit
from atomic_screen import Atomic
from sim.general import envelope


class FileScreen(Atomic):
    atomic_screen=False


def sample():
    rows=audit.weighted([15,10,100])
    # Names a,b,c,d correspond to bits 1,2,4,8. Record c becomes free.
    last=tuple(min(8,7*bool(x&1)+5*bool(x&10)) for x in range(16))
    rows.append(last)
    prior=()
    for r in rows:
        prior,c,real=envelope(r,prior,check=True)
        assert prior==c
    return rows


def main():
    rows=sample()
    meter=Counter()
    for cls in (FileScreen,Atomic):
        g=cls()
        for r in rows[:-1]:
            g.advance(r)
        assert any([a.mask for a in f.atoms]==[1,2] for f in g.files())
        g.advance(rows[-1])
        assert g.Q==5
        sid=g.snapshots[-1]
        fee=sum(g.c[g.atoms[i].mask] for i in sid)
        print(cls.__name__,'last row',rows[-1])
        print('packet',g.P,'snapshot',sid,'post-fee',fee,
              'reserve',g.reserve[-1],'proposed larger reserve',g.kappa*g.Q)
        if cls is FileScreen:
            assert g.P==5 and fee==7
            assert g.reserve[-1]+fee<=g.kappa*g.c[15]
            assert g.kappa*g.Q+fee==Q(73,4)>g.kappa*g.c[15]==18
        else:
            assert g.P==8 and fee==0
            assert not sid and g.reserve[-1]==g.kappa*g.Q
    # Check all paths ending in one full comparison purchase at step four.
    audit.CORE=Atomic
    paths=([a,b,c,(15,)] for a in audit.allcovers(1)
                         for b in audit.allcovers(2)
                         for c in audit.allcovers(3))
    audit.cases(rows,paths,meter)
    print(dict(meter))
    print('PASS')


if __name__=='__main__':
    main()
