"""Segmented geometric waiting laws. Parameter search, not proof."""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
import itertools as it


def step(state, r, F, c, n, D, tail=1., iters=3):
    h,u,v,z,d,cut = state
    nseg=int(round(tail*n))
    y=np.arange(nseg+1)/n
    P = np.exp(-y)
    p=np.r_[-np.diff(P),P[-1]]
    ulen=np.r_[np.ones(nseg)/n,0]
    m=np.r_[np.full(nseg,1-1/n/np.expm1(1/n)),1.]
    d0=d*(y<cut-1e-8)
    R=r[:,None]
    a=(1-h)*R
    b=u*R
    B=v*R
    j0=np.zeros((len(r),len(p)),dtype=int)
    gain=np.zeros_like(j0,dtype=float)
    for _ in range(iters+1):
        rate=1-D[j0]-d0
        X=np.cumsum(rate*ulen,axis=-1)+rate*(m-ulen)
        U = np.maximum(a-X,0)
        V = np.maximum(a+b-2*X,U)
        HH = np.maximum(V,a+b-R*(1-z)-X)
        H = np.maximum(HH,a+B-3*X)
        values = ((c+F[:,1,None,None])*H + F[:,0,None,None] +
                  F[:,2,None,None]*U+F[:,3,None,None]*V + F[:,4,None,None]*R +
                  (2*c-3+gain)*D[:,None,None])
        j=values.argmax(0)
        s = np.where(HH>V,3,np.where(V==0,0,np.where(V>U,2,1)))
        s = np.where(H>HH,4,s)
        L=(U>0).astype(int)
        t=np.where(V>U,2,L)
        A=c+F[j,1]
        B1=F[j,2]
        C=F[j,3]
        slope=A*np.choose(s,[0,1,2,1,3])+B1*L+C*t
        tmp=slope*p
        gain=(np.cumsum(tmp[:,::-1],axis=-1)[:,::-1]-tmp)*ulen/p + slope*m
        if np.array_equal(j0,j):break
        j0=j
    # Optimize the action using the actual integrated prices, recomputing
    # payoffs for that transition and then an affine supporting function.
    rate=1-D[j]-d0
    X=np.cumsum(rate*ulen,axis=-1)+rate*(m-ulen)
    U=np.maximum(a-X,0)
    V=np.maximum(a+b-2*X,U)
    HH=np.maximum(V,a+b-R*(1-z)-X)
    H=np.maximum(HH,a+B-3*X)
    s=np.where(HH>V,3,np.where(V==0,0,np.where(V>U,2,1)))
    s=np.where(H>HH,4,s)
    L=(U>0).astype(int)
    t=np.where(V>U,2,L)
    values=A*H+F[j,0]+B1*U+C*V+F[j,4]*R+(2*c-3)*D[j]
    val=1+(1-c)/r-c*r+np.sum(p*values,axis=1)
    ix=val.argmax()
    j,s,L,t,A,B1,C=[w[ix] for w in (j,s,L,t,A,B1,C)]
    R=r[ix]
    alpha=val[ix]
    beta=-R*np.sum(p*(A*(s>0)+B1*L+C*(t>0)))
    gamma=R*np.sum(p*(A*((s==2)|(s==3))+C*(t==2)))
    eta=R*np.sum(p*A*(s>=4))
    delta=R*np.sum(p*A*(s==3))
    policy=[(sum(1 for _ in items),)+tuple(map(int,key)) for key,items in it.groupby(zip(j,s,L,t))]
    return (alpha-h*beta-u*gamma-v*eta-z*delta,beta,gamma,eta,delta),R,policy


def search(c=1.25,n=50,ds=(0,.12),cuts=(.3,),N=7,its=11,dr=6,tail=1.0,limits=(478,600)):
    states=[(i*.50/(N-1),)*3+(.58,) for i in range(N)]
    states.extend([(.5,.32,.5,.54),(.4,.28,.4,.53),(.3,.2,.3,.52)])
    states=[s+(d,cut) for d in ds for cut in (cuts if d else (0,)) for s in states]
    assert all(abs(cut*n-round(cut*n))<1e-9 for cut in cuts)
    D=np.array([s[4]*(1-np.exp(-s[5])) for s in states])
    r=np.arange(*limits,dr)/1000
    F=np.zeros((len(states),5))
    for _ in range(its):
        info=[step(state,r,F,c,n,D,tail) for state in states]
        F=np.array([line[0] for line in info])
        g=F[0,0]
        F[:,0]-=g
    return F,g,info,states,D


def certificate(N=8, cuts=(.22,.44,.68), n=50, iterations=16, target=1.255):
    F, g, info, states, _ = search(c=target, n=n, N=N, ds=(0,.4), cuts=cuts,
                                   its=iterations, dr=4, limits=(476,601))
    pending = [0]
    for i in pending:
        for _, j, *_ in info[i][2]:
            if j not in pending:
                pending.append(j)
    rows=[]
    for i in pending:
        _, r, actions = info[i]
        rows.append([round(1000*r), round(states[i][-1]*n),
                     [round(float(x)*10**8) for x in F[i]],
                     [[length,pending.index(j),a,b,d] for length,j,a,b,d in actions]])
    return rows


if __name__ == "__main__":
    import json
    print(json.dumps(certificate(), separators=(",",":")))
