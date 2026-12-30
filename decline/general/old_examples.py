"""Finite extremal, packet-replacement, and disappearing-file examples."""
from collections import Counter

from audit import weighted,rewrite,payments
from old_screen import Old
from sim.general import envelope


def tight():
    # Empty interleavings are harmless. The oldest file is still active
    # at the second insertion but subsequently becomes free.
    rows=[(0,1),(0,1,0,1),(0,)*8]
    path=[(1,),(1,2),(2,5)]
    return rows,path


def gap():
    # A component appears, disappears, and reappears between the second
    # and third samples. No actual lifetime may be charged twice.
    rows=weighted([1,2,None,None,3,None,4,None])
    path=[(1,),(1,2),(2,3),(1,2),(1,2,4),(1,2,4),(1,2,4,8),(7,8)]
    return rows,path


def packets():
    rows=weighted([60,50,40,30,20,1000])
    rows.append(tuple(rows[2][x&7]+2*bool(x&56)+bool(x&64) for x in range(128)))
    rows.append((0,)+(1,)*255)
    path=[(len(row)-1,) for row in rows]
    return rows,path


def main():
    for fn in (tight,gap,packets):
        rows,path=fn()
        meter=Counter()
        a=Old()
        prev=()
        for row in rows:
            prev,c,_=envelope(row,prev,check=True)
            assert c==prev
            a.advance(row)
        nf,B,R,Bp,Rp=rewrite(path,rows,a.crows,meter)
        payments(a,nf,B,R,Bp,Rp,meter)
        before=sum(row[comp[0]&~b] for row,comp,b in zip(rows,nf,a.batches) if b)
        print(fn.__name__, 'B, R', B,R,'NF full, old-only, R',Bp,before,Rp)
        print('components', [comp[0] for comp in nf])
        print('packets',a.P,'replaced',a.stats['replaced'])
        print(dict(meter))
        if fn is tight:
            assert before==B==1 and Bp==2
        if fn is packets:
            assert a.P==3 and a.stats['replaced']==1
    print('PASS')


if __name__=='__main__':
    main()
