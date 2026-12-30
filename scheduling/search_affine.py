"""Optional exploratory search for parameters. The final audit uses only rationals."""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np
import itertools as it


def transitions(h, u, v, z, r, F, c, n):
    x = np.arange(n+1) / n
    p = np.r_[-np.diff(np.exp(-x)), np.exp(-1)]
    b = np.r_[-np.diff((1+x)*np.exp(-x)), 2*np.exp(-1)]
    X = b/p
    a = (1-h)*r[:,None]
    y = u*r[:,None]
    U = np.maximum(a-X, 0)
    V = np.maximum(a+y-2*X, U)
    HH = np.maximum(V,a+y-r[:,None]*(1-z)-X)
    H = np.maximum(HH,a+v*r[:,None]-3*X)
    values = ((c+F[:,1,None,None])*H + F[:,0,None,None]
              + F[:,2,None,None]*U + F[:,3,None,None]*V + F[:,4,None,None]*r[:,None])
    val = 1+(1-c)/r-c*r+np.sum(p*values.max(0),axis=1)
    ix = val.argmax()
    j = values[:,ix].argmax(0)
    A = c+F[j,1]
    B = F[j,2]
    C = F[j,3]
    s = np.where(HH[ix]>V[ix],3,np.where(V[ix]==0,0,np.where(V[ix]>U[ix],2,1)))
    s = np.where(H[ix]>HH[ix],4,s)
    L = (U[ix]>0).astype(int)
    t = np.where(V[ix]>U[ix],2,L)
    R = r[ix]
    alpha = val[ix]
    beta = -R*np.sum(p*(A*(s>0)+B*L+C*(t>0)))
    gamma = R*np.sum(p*(A*((s==2)|(s==3))+C*(t==2)))
    eta = R*np.sum(p*A*(s>=4))
    delta = R*np.sum(p*A*(s==3))
    policy = [(sum(1 for _ in items),)+tuple(map(int,key)) for key,items in it.groupby(zip(j,s,L,t))]
    return (alpha-h*beta-u*gamma-v*eta-z*delta,beta,gamma,eta,delta), R, policy


def search(N=6,n=100,c=1.2488):
    states = [(i*.50/(N-1),)*3+(.58,) for i in range(N)]
    states.extend([(.5,.32,.5,.54),(.4,.28,.4,.53),(.3,.2,.3,.52)])
    r = np.arange(492,593,4)/1000
    F = np.zeros((len(states),5))
    for _ in range(13):
        info = [transitions(*state,r,F,c,n) for state in states]
        F = np.array([line[0] for line in info])
        g = F[0,0]
        F[:,0]-=g
    return F, g, info


if __name__ == '__main__':
    import json
    F, g, info = search(8,n=100,c=1.249)
    print(json.dumps([[round(r*1000),[round(float(t)*10**7) for t in row],policy]
                      for row,(_,r,policy) in zip(F,info)],separators=(',',':')))
