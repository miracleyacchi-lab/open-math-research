"""Independent local finite-field and coordinate checks, NOT a global tensor witness."""
import numpy as np
from random import Random
rng=Random(27124)
P=1009
def rank(X):
    X=np.array(X,dtype=np.int64)%P
    r=0
    for j in range(X.shape[1]):
        nz=np.flatnonzero(X[r:,j])
        if not len(nz):continue
        i=r+nz[0];X[[r,i]]=X[[i,r]]
        X[r]=(X[r]*pow(int(X[r,j]),-1,P))%P
        if r+1<len(X):X[r+1:]=(X[r+1:]-X[r+1:,j,None]*X[r])%P
        r+=1
        if r==len(X):break
    return r
def overlap(ell,trans):
    A=2*ell;B=6*ell
    D=3*ell*(ell-1)-1;N=A*B-D
    X=np.array([[rng.randrange(P) for _ in range(A)] for i in range(N)])
    Y=np.array([[rng.randrange(P) for _ in range(B)] for i in range(N)])
    i,k,beta=ell-2,ell-1,ell
    if trans:X[i]=X[beta]
    else:Y[i]=Y[beta]
    def row(x,y):return np.outer(X[x],Y[y]).flatten()
    M=[row(j,j) for j in range(N)]
    for z in range(3):
        for a in range(z*ell,(z+1)*ell):
            for b in range(z*ell,(z+1)*ell):
                if a!=b and (a,b) not in [(i,k),(k,i)]:M.append(row(a,b))
    M.append(row(beta,k) if trans else row(k,beta))
    assert len(M)==A*B
    r=rank(M);assert r==A*B
    return r
def two_rect(t,s,trans):
    A=t+1;B=t+s+2
    cells=set()
    for j,w in [(0,t),(t,s)]:
        for x in range(w):
            for y in range(w):
                cells.add((x,j+y))
    if trans:
        special={(t,0),(t,1),(0,t+s),(t,t+s)}
    else:
        special={(0,t+s),(1,t+s),(t,0),(t,t+s)}
    assert len(special)==4 and not(cells&special)
    cells |= special
    cells |= {(x,y) for x in range(A) for y in range(B)}
    assert len(cells)==A*B
    return len(cells)
print('overlapping normalized fixed-field ranks',[(ell,tr,overlap(ell,tr)) for ell in (3,4,5) for tr in (False,True)])
print('two-column-block coordinate ranks',[(t,s,tr,two_rect(t,s,tr)) for t in (4,5,7,21) for s in (2,t) for tr in (False,True)])
