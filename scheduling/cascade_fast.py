"""Compact whole-file scheduler for the chained rebate rule."""
from dataclasses import replace
from fractions import Fraction as Q
from cascade import Cascade
from escrow import File,Reservation
from precursor import union
from precursor_fast import FastPrecursor,phase


class FastCascade(FastPrecursor):
    t = Cascade.t
    alpha = Cascade.alpha
    epsilon = Cascade.epsilon
    k = Cascade.k

    @staticmethod
    def state(p):
        if p.solo:
            return phase(p),Q(0),'solo',None
        return phase(p),p.carry,p.label,p.aside.mask if p.aside else None

    @staticmethod
    def translate(p,delta):
        def move(f):
            return replace(f,end=f.end+delta) if f else f
        return Reservation(move(p.owner),move(p.group),tuple(move(f) for f in p.outside),
                           p.overflow,move(p.aside),p.carry,p.label)

    def construct(self,s,owner,parts,L,marked):
        e = owner.end
        D = e-s
        parts.sort(key=lambda f:(f.end,f.mask!=marked,f.mask))
        if L:
            self.stats['marked'] += 1
            assert parts[0].mask==marked and parts[0].end==s
            assert L<=3*D/20 and parts[0].mass>=self.k*L
        n = 0
        p = Q(0)
        for f in parts:
            if p+f.mass+L>self.t*D:
                break
            n += 1
            p += f.mass
        outside = tuple(parts[n:])
        if n==0:
            return Reservation(owner,None,outside,bool(outside),None,Q(0),
                               'large' if outside else 'solo')
        d = outside[0].end if outside else e
        f = max(parts[n-1].end,s+(D+L-self.alpha*p)/self.t)
        joint = False
        z = None
        credit = Q(0)
        label = 'ordinary'
        if f>d:
            f = d
            b = outside[0].mass
            shortage = D+L+p-self.t*(d-s)-self.alpha*(p+b)
            if shortage<=0:
                label = 'pair'
                joint = True
            elif L and parts[0].mass>=shortage+(d-s):
                label = 'triple'
                joint = True
                z = replace(parts[0],end=d)
            else:
                label = 'pass'
                credit = D+L-self.alpha*p-self.t*(d-s)
                assert 0<credit<=b/self.k
        chosen = parts[int(bool(z)):n]
        group = (File(union(chosen),p-(z.mass if z else 0),f,1) if chosen else None)
        return Reservation(owner,group,outside,joint,z,credit,label)

    def issue(self,s,mask=0,trigger=None):
        rem = []
        L = Q(0)
        marked = None
        if trigger is None:
            base = s
        else:
            self.pools.remove(trigger)
            base = trigger.owner.end
            if trigger.solo:
                mask = trigger.owner.mask
            else:
                # All files named in this reservation are complete files.
                if trigger.group:
                    mask |= trigger.group.mask
                if trigger.aside:
                    mask |= trigger.aside.mask
                if trigger.overflow:
                    mask |= trigger.outside[0].mask
                if trigger.carry:
                    L = trigger.carry
                    marked = trigger.outside[0].mask
                rem.extend(h for h in trigger.files if not h.mask&mask)
        w = self.weight(mask)
        e = base+w
        keep = []
        for p in self.pools:
            if p.owner.end<=e:
                rem.extend(p.files)
            else:
                keep.append(p)
        new = self.construct(s,File(mask,w,e),rem,L,marked)
        changed = len(keep)<len(self.pools) or (
            trigger is not None and len(new.files)<len(trigger.files))
        self.pools = keep+[new]
        self.stats['events'] += 1
        if changed and trigger is not None:
            self.stats['structural'] += 1
        return changed
