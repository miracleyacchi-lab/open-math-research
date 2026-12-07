"""Exact literal Jacobian prefix ranks; no jet or sector rank assumed."""
import numpy as np
from numba import njit
@njit
def insert(R,pres,row,p,inv):
    n=len(row)
    for j in range(n):
        v=row[j]%p
        if v==0:continue
        if pres[j]:
            for k in range(j,n):row[k]=(row[k]-v*R[j,k])%p
        else:
            for k in range(j,n):R[j,k]=row[k]*inv[v]%p
            pres[j]=True
            return 1
    return 0

def check(d,b,c,t,p,seed,q=None):
    n=d*b*c; rng=np.random.default_rng(seed)
    I=[np.eye(k,dtype=np.int64) for k in (d,b,c)]
    vec=lambda k:rng.integers(1,p,k,dtype=np.int64)
    pts=[]
    if q is None:
        pts=[tuple(J[i] for J in I) for i in range(t)]
    else:
        pts=[(vec(d),I[1][i],I[2][i]) for i in range(d)]
        for j in range(q):
            off=d+2*j
            for _ in range(d):
                y=np.zeros(b,dtype=np.int64);z=np.zeros(c,dtype=np.int64)
                y[:d]=vec(d);z[:d]=vec(d);y[off:off+2]=vec(2);z[off:off+2]=vec(2)
                pts.append((vec(d),y,z))
    assert len(pts)==t
    R=np.zeros((n,n),dtype=np.int64);pres=np.zeros(n,dtype=np.bool_)
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    prod=lambda x,y,z:np.multiply.outer(np.multiply.outer(x,y),z).ravel()%p
    rank=0
    for x,y,z in pts:
        for xx in I[0]:rank+=insert(R,pres,prod(xx,y,z),p,inv)
        for yy in I[1]:rank+=insert(R,pres,prod(x,yy,z),p,inv)
        for zz in I[2]:rank+=insert(R,pres,prod(x,y,zz),p,inv)
    D=n-t*(d+b+c-2)
    if q is None:
        Emax=b*c-t
        corank=lambda E:t*max(0,(b-1)*(c-1)-(t-1)-E)+(d-t)*max(0,b*c-t-E)
    else:
        f=b-d-2*q;g=c-d-2*q
        assert D==d*((d-1+q)*(d-2+f+g)+f*g)
        Emax=D//d;corank=lambda E:max(0,D-d*E)
    for E in range(Emax+1):
        assert rank==n-corank(E),(d,b,c,t,p,E,rank,n-corank(E))
        if E<Emax:
            y,z=vec(b),vec(c)
            for x in I[0]:rank+=insert(R,pres,prod(x,y,z),p,inv)
    print('PASS',p,seed,(d,b,c,t),q,'prefixes',Emax+1,'rank',rank,flush=True)
    return Emax+1
if __name__=='__main__':
    cases=[(4,0,1,2),(4,1,0,0),(4,2,1,2),(5,0,0,1),(5,1,1,2),(5,2,0,0),(6,1,0,1),(6,2,1,1),(7,1,1,2),(8,1,0,1),(9,1,0,0)]
    low=[(5,4,6,3),(6,5,5,2),(8,4,5,4),(7,5,6,5)]
    tests=total=0
    for p in (1009,1013):
        for i,(d,q,f,g) in enumerate(cases):
            total+=check(d,d+2*q+f,d+2*q+g,d*(q+1),p,20261208+100*i+p,q);tests+=1
        for i,args in enumerate(low):
            total+=check(*args,p,1234+i+p);tests+=1
    print('SUCCESS',tests,'cases',total,'exact prefix ranks',flush=True)
