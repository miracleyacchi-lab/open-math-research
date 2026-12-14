"""Exact regression checks on actual graph-supported marked conormal constraints.
Expected output: each of the 12 cases has rank gj-1 at epsilon=0 and gj at epsilon=1 over F_1009.
Not a proof for arbitrary parameters; see PROOF.md.
"""
import numpy as np
from itertools import product
P=1009

def kernel(M):
    M=np.array(M,dtype=np.int64)%P
    m,n=M.shape;r=0;piv=[]
    for j in range(n):
        if r==m:break
        ks=np.flatnonzero(M[r:,j])
        if not len(ks):continue
        k=r+int(ks[0]);M[[r,k]]=M[[k,r]]
        M[r]=M[r]*pow(int(M[r,j]),-1,P)%P
        col=M[:,j].copy();col[r]=0
        M=(M-col[:,None]*M[r])%P
        piv.append(j);r+=1
    free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        K[i,j]=1
        for k,p in enumerate(piv):K[i,p]=-M[k,j]%P
    return K

def build(g,j,l,d,eps):
    A=l+1;assert g>=3 and j>=2 and l>=(g-1)*(j-1) and d>=g*j
    E={(r,c) for c in range(2*g) for r in {c%g,(c+1)%g}}
    X=np.ones((g,A),dtype=np.int64);Z=np.ones((g,d),dtype=np.int64)
    for i in range(g):X[i,i]=2;Z[i,i]=2
    Z[0,g+1]=(1+eps)%P;assert Z[0,g+1]
    x0=np.ones(A,dtype=np.int64);row=g
    for b in range(2,j):
        rr=[0]+list(range(row,row+g-1));row+=g-1
        for k in range(g):
            c=b*g+k;E.add((rr[k],c));E.add((rr[(k+1)%g],c))
            for i in range(g):Z[i,c]=pow(i+2,k,P)
        for k,r in enumerate(rr[1:],2):X[:,r]=X[:,0];x0[r]=k
    for r in range(row,A):E.add((r,0))
    for c in range(j*g,d):E.add((0,c))
    E=sorted(E);n=l*(d-1)-j+1
    assert len(E)==l+d+j+g-1
    other=sorted(set(product(range(A),range(d)))-set(E));assert len(other)==n-g
    return E,other,X,Z,x0

def check(g,j,l,d,eps):
    E,other,X,Z,x0=build(g,j,l,d,eps);A=l+1
    out=[]
    for i in range(g):
        L=[[int(r==rr)*int(Z[i,c]) for rr,c in E] for r in range(A)]
        L += [[int(c==cc)*int(X[i,r]) for r,cc in E] for c in range(d)]
        L += [[int(X[k,r])*int(Z[k,c])%P for r,c in E] for k in range(g) if k!=i]
        K=kernel(L);assert len(K)==j,(g,j,l,d,eps,i,len(K))
        for v in K:
            F=np.zeros((A,d),dtype=np.int64)
            for (r,c),val in zip(E,v):F[r,c]=val
            assert np.all((X[i]@F)%P==0) and np.all((F@Z[i])%P==0)
            assert np.all(np.sum((X@F)*Z,axis=1)%P==0)
            assert all(F[r,c]==0 for r,c in other)
            out.append(x0@F%P)
    return d-len(kernel(out))

if __name__=='__main__':
    for g,j,pad in [(3,2,0),(4,2,0),(5,2,0),(8,2,0),(16,2,0),(3,3,0),(5,3,0),(8,3,0),(4,4,0),(7,5,0),(3,2,3),(6,3,2)]:
        l=(g-1)*(j-1)+pad;d=g*j+pad
        before=check(g,j,l,d,0);assert before==g*j-1,(g,j,before)
        after=check(g,j,l,d,1);assert after==g*j,(g,j,after)
        print(f'g={g} j={j} l={l} d={d}: before {before}/{g*j}; after {after}/{g*j}, eps=1')

# Observed output (2026-12-15 JST):
# g=3 j=2 l=2 d=6: before 5/6; after 6/6, eps=1
# g=4 j=2 l=3 d=8: before 7/8; after 8/8, eps=1
# g=5 j=2 l=4 d=10: before 9/10; after 10/10, eps=1
# g=8 j=2 l=7 d=16: before 15/16; after 16/16, eps=1
# g=16 j=2 l=15 d=32: before 31/32; after 32/32, eps=1
# g=3 j=3 l=4 d=9: before 8/9; after 9/9, eps=1
# g=5 j=3 l=8 d=15: before 14/15; after 15/15, eps=1
# g=8 j=3 l=14 d=24: before 23/24; after 24/24, eps=1
# g=4 j=4 l=9 d=16: before 15/16; after 16/16, eps=1
# g=7 j=5 l=24 d=35: before 34/35; after 35/35, eps=1
# g=3 j=2 l=5 d=9: before 5/6; after 6/6, eps=1
# g=6 j=3 l=12 d=20: before 17/18; after 18/18, eps=1
