"""A direct recurrence for repeated cold transfers in pilot.Freeze."""
from __future__ import annotations
from pilot import Freeze


def path(depth):
    # The first seven records give s=24, the state in the proof.
    xs=[(0,0,9),(3,0,4),(6,2,9),(7,3,8),(8,4,4),(10,5,25),(23,6,12)]
    s,a,b,d,r,v=24,33,38,23,12,11
    levels=[]
    for i in range(depth):
        h=b-d+3
        assert d>2 and 0<h<=a and a<=b and b<2*a and 2<=v<d
        levels.append((s,a,b,d,r,h))
        xs.extend([(s+1,len(xs),b+1),(s+d-1,len(xs)+1,h)])
        s,a,b,d,r,v=s+d,a+h,2*b+1,h-1+r,h,h-1
    return xs,levels,(s,a,b,d,r,v)


def main():
    for depth in (1,2,4,8,16,32,64,128):
        xs,levels,last=path(depth)
        s,a,b,d,r,v=last
        c=Freeze().run(xs,s+1)
        p=c.groups[-1]
        assert len(p.other)==1 and p.g==a and p.end==s+d
        assert p.other[0].nominal==b and p.other[0].end==s+v
        assert c.repeats[0]==depth+1
        assert c.seen_bad=={0}
        print(depth,'transfers',c.repeats[0],'events',c.events,
              'D/W',round(float(c.D/c.W),6),'growth',int(b))
    print("PASS")


if __name__=='__main__':
    main()
