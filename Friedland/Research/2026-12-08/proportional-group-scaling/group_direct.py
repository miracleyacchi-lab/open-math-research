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

def direct(d,b,c,t,p,seed):
    n=d*b*c;rng=np.random.default_rng(seed)
    I=[np.eye(k,dtype=np.int64) for k in (d,b,c)]
    vec=lambda k:rng.integers(1,p,k,dtype=np.int64)
    R=np.zeros((n,n),dtype=np.int64);pres=np.zeros(n,dtype=np.bool_)
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    prod=lambda x,y,z:np.multiply.outer(np.multiply.outer(x,y),z).ravel()%p
    rank=0
    for _ in range(t):
        x,y,z=vec(d),vec(b),vec(c)
        for xx in I[0]:rank+=insert(R,pres,prod(xx,y,z),p,inv)
        for yy in I[1]:rank+=insert(R,pres,prod(x,yy,z),p,inv)
        for zz in I[2]:rank+=insert(R,pres,prod(x,y,zz),p,inv)
    D=n-t*(d+b+c-2);Emax=(max(0,D)+d-1)//d
    for E in range(Emax+1):
        assert rank==n-max(0,D-d*E),(d,b,c,t,p,E,rank,n-max(0,D-d*E))
        if E<Emax:
            y,z=vec(b),vec(c)
            for x in I[0]:rank+=insert(R,pres,prod(x,y,z),p,inv)
    print('PASS',p,(d,b,c,t),'D',D,'prefixes',Emax+1,flush=True)
    return Emax+1

if __name__=='__main__':
    cases=[(4,3,4,6),(6,3,8,9),(6,5,6,15),(8,5,7,20),(10,3,6,15),(10,6,8,30),(12,4,7,24),(5,3,4,5),(5,5,8,10),(7,5,8,14),(9,7,10,27),(11,3,7,11),(13,5,9,26)]
    total=0
    for p in (1009,1013):
        for i,args in enumerate(cases):total+=direct(*args,p,20261208+100*i+p)
    print('SUCCESS',2*len(cases),'cases',total,'exact prefixes')
