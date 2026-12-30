"""Negative regression. This is not an upper-bound implementation."""
from booking import Scheduler


def trace(weights):
    a = Scheduler(record_obstructions=True)
    for w in weights:
        a.next((w,))
    print("births",weights)
    print("cover",sorted(a.cover))
    print("bookings: id, made, ready, service, mask, rule")
    for h in a.entries.values():
        print(h.uid,h.made,h.ready,(str(h.start),str(h.owner.end)),h.owner.mask,h.kind)
    print("failed columns [start, stop), excess over old-item fee",a.obstructions)
    return a


if __name__ == '__main__':
    a = trace((1,1,1))
    assert (1,3,3) in a.obstructions
    assert a.duals==[[1],[1,1],[1,1,1]]
    b = trace((10,25,60,200))
    assert b.entries[6].owner.mask==3 and b.entries[8].owner.mask==7
    assert b.entries[6].ready>b.now and b.entries[8].ready>b.now
    assert b.entries[5].owner.mask==4 and b.entries[7].owner.mask==8
