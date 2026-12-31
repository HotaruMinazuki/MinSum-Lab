"""Causal controller from scheduling/three_prices.md, for exact rational inputs."""
from fractions import Fraction as Q

from .model import union
from .three_wait import FourthArrival


X = Q("0.75326")
R = 1+X


def polynomial(x):
    return (((9*x+14)*x+6)*x-11)*x-4


def sign(a, b=0, c=0):
    """Sign of a + b*alpha + c*alpha^2 by nested rational intervals."""
    if b == c == 0:
        return (a > 0) - (a < 0)
    lo,hi = X,Q("0.75327")
    while True:
        lower = a+b*(lo if b>=0 else hi)+c*(lo if c>=0 else hi)**2
        upper = a+b*(hi if b>=0 else lo)+c*(hi if c>=0 else lo)**2
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        mid = (lo+hi)/2
        if polynomial(mid) < 0:
            lo = mid
        else:
            hi = mid


def second(u,v,t):
    """Return action, affine pair time, full time and box membership."""
    g = 1+u
    P = u+v+2*t
    a,h = min(u,1),min(u,1-t)
    d = g-h
    box = 395 <= 1000*u <= 397 and 417 <= 1000*v <= 420 and 1000*t <= 1
    if X*P >= g:
        return "full", None, 0, box
    if box:
        # B = -v-d + alpha*(P+g+d)
        if sign(-v-2*d,P+g+d) >= 0:
            return "none",None,d,True
        j,k = -a-2*v-d,P+g+d
        if sign(-v,3*j,3*k) <= 0:
            return "now",(0,0),d,True
        return "later",(j,k),d,True
    B = X*P+X*g-v-(1-X)*d
    if B >= d:
        return "none",None,d,False
    delay = B-a-v
    spare = R*min(3*delay,h+2*delay)-3*delay
    if X*P >= a and B >= a and (delay <= 0 or spare <= v):
        return "now",(0,0),d,False
    assert delay >= 0 and X*P+spare >= a+v
    return "later",(delay,0),d,False


def offsets(u,v,t,s):
    g = 1+u
    G = g+v
    h = min(u,1-t)
    l = min(3*s,h+2*s,g+s)
    f = {1:G+l,2:min(g+s,1-t+2*s+v,3*s+u+v,2*s+2*u+v),
         3:min(h+2*s,3*s+v),4:3*s}
    return l,f


def third(u,v,w,t,s,prior,paired):
    action,delay,_,box = prior
    P = u+v+2*t
    g,G = 1+u,1+u+v
    l,f = offsets(u,v,t,s)
    D = max(Q(f[1]-f[j],j-1) for j in (2,3,4))
    if paired:
        a = min(1,u)
        k,m,small = 3,min(g-a,a+v),0
        c0,c1 = P+2*s+a,0
        if action == "later":
            c0 += v+delay[0]
            c1 = delay[1]
        if box:
            q0,q1 = P+l-c0,P+l+w-c1
            if sign(q0-G,q1) >= 0:
                return "full",0,0
            if sign(q0-m,q1) >= 0:
                return "now",0,D
            return "three",None,D
        assert c1 == 0
    else:
        k,m,small = 4,G-max(1,u,v),min(1,u,v)
        c0 = P+3*s
    q = R*(P+l)-c0+X*w
    E = q+X*G-w-(1-X)*D
    assert q >= 0
    if q >= G:
        return "full",0,0
    if q >= m and E >= m:
        return "now",0,D
    if q >= small and E >= small+D:
        return "three",None,D
    y = max([0]+[(m+w-q-R*(f[j]-l))/(R*j-k) for j in f if R*j > k])
    assert 0 <= y <= D and m+w+(k-2)*y <= E
    assert all(m+w+k*y <= q+R*(f[j]-l+j*y) for j in f)
    return "later",y,D


class ThreePrices:
    def __init__(self):
        self.old = self.all = self.count = 0
        self.events = []

    def reset(self):
        self.old = self.all
        self.count = 0
        return (self.all,) if self.all else ()

    def step(self, day, batch, cover, weight):
        if union(cover) != self.all:
            raise ValueError("inconsistent prior cover")
        if batch:
            if self.count >= 3:
                raise FourthArrival("fourth batch before full consolidation")
            self.all |= batch
            self.count += 1
            if self.count == 1:
                self.unit = Q(weight(self.old))
                if not self.unit:
                    return self.reset()
                self.u = weight(batch)/self.unit
                self.end = 0 if X*self.u >= 1 else 1
                self.pending = self.old,batch
                self.events.append((day,"first.full" if not self.end else "first.wait"))
            elif self.count == 2:
                self.t = Q(day-self.start)/self.unit
                self.v = weight(batch)/self.unit
                self.prior = second(self.u,self.v,self.t)
                action,self.delay,self.end,box = self.prior
                light,heavy = sorted(cover,key=lambda i:(weight(i),i))
                self.reduced = heavy,light|batch
                self.pending = (*cover,batch)
                self.events.append((day,("box." if box else "second.")+action))
            else:
                s = Q(day-self.start)/self.unit
                w = weight(batch)/self.unit
                paired = len(cover) == 2
                action,self.y,self.end = third(self.u,self.v,w,self.t,s,self.prior,paired)
                files = sorted(cover,key=lambda i:(weight(i),i))
                self.reduced = files[-1],union(files[:-1])|batch
                self.pending = (*cover,batch)
                if action == "three" and not paired:
                    self.pending = (*files[1:],files[0]|batch)
                self.events.append((day,("critical." if paired and self.prior[3]
                                         else "third.")+action))
            self.start = day
        if not self.count:
            return (self.old,) if self.old else ()
        age = Q(day-self.start+1)/self.unit
        if age >= self.end:
            return self.reset()
        if self.count == 2 and self.delay is not None:
            a,b = self.delay
            if sign(age-a,-b) >= 0:
                return self.reduced
        if self.count == 3 and self.y is not None and age >= self.y:
            return self.reduced
        return self.pending
