"""Literal original tangent ranks for selected rational-normal-curve factors."""
import numpy as np
from check import rank

def curve(a,b,c,prime):
    r=(a*b*c+a+b+c-3)//(a+b+c-2);rng=np.random.default_rng(90261210+a*10000+b*100+c)
    Y=rng.integers(0,1009,(r,b),dtype=np.int64);Z=rng.integers(0,1009,(r,c),dtype=np.int64)
    X=np.array([[pow(i,j,prime) for j in range(a)] for i in range(1,r+1)],np.int64)
    def deg(n):
        d,t=divmod(r-n,n);return [d]*(n-t)+[d+1]*t
    pre=sum(max(0,a-2-e-f) for e in deg(b) for f in deg(c));lb=max(0,pre-(a-2)*r)
    E,F,G=(np.eye(n,dtype=np.int64) for n in (a,b,c));cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',u,y,z).ravel()%prime for u in E)
        cols.extend(np.einsum('i,j,k->ijk',x,v,z).ravel()%prime for v in F)
        cols.extend(np.einsum('i,j,k->ijk',x,y,w).ravel()%prime for w in G)
    defect=a*b*c-rank(np.stack(cols,axis=1),prime)
    assert defect>=lb
    print('curve',a,b,c,r,prime,'pred-before-diagonal',pre,'lower',lb,'observed',defect,flush=True)

if __name__=='__main__':
    for a,b,c in [(6,6,7),(6,10,11),(6,10,14),(8,8,9),(6,17,24)]:
        for p in (1009,1013):curve(a,b,c,p)
