"""Exact modular local witnesses and actual augmented-limit tangent ranks."""
import numpy as np
from itertools import product

def rref(M,p,full=False):
    A=np.array(M,dtype=np.int64,copy=True)%p
    n,d=A.shape; piv=[]; i=0
    for j in range(d):
        ids=np.flatnonzero(A[i:,j]);
        if not len(ids): continue
        l=i+int(ids[0]); A[[i,l]]=A[[l,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        if full:
            ix=np.flatnonzero(A[:,j]); ix=ix[ix!=i]
        else: ix=np.flatnonzero(A[i+1:,j])+i+1
        A[ix,j:]=(A[ix,j:]-A[ix,j,None]*A[i,j:])%p
        piv.append(j); i+=1
        if i==n: break
    return A,piv

def rank(M,p): return len(rref(M,p)[1])

def null(M,p):
    A,ps=rref(M,p,True); d=A.shape[1]; fs=[j for j in range(d) if j not in ps]; Q=np.zeros((d,len(fs)),dtype=np.int64)
    Q[fs,np.arange(len(fs))]=1
    for i,j in enumerate(ps): Q[j,:]=-A[i,fs]%p
    assert np.all((np.asarray(M)@Q)%p==0)
    return Q

def local(k,B,q,p,seed):
    rng=np.random.default_rng(seed); m=k*q; c=k*((k+1)*q+B-2); s=c-m; sp=s-k*m; n=(B-k-2)*m
    assert 0<=sp<=m and q*sp==k*m+n
    M=rng.integers(0,p,(m,m)); assert rank(M,p)==m
    blocks=np.split(M,k,axis=1); J=sum(blocks)%p; assert rank(J,p)==q
    # Verify actual per-label collision plus diagonal system, not just the capacity identity.
    for i in range(m):
        rows=np.zeros((m+k+1,(k+1)*q),dtype=np.int64)
        rows[:m,:]=np.concatenate([J,*blocks],axis=1)
        for h,V in enumerate([J,*blocks]): rows[m+h,h*q:(h+1)*q]=V[i]
        N=null(rows,p); E=np.stack([V[i] for V in blocks]); assert rank(E,p)==k
        assert N.shape[1]==q-k and rank(N[:q],p)==q-k and np.all(E@N[:q]%p==0)
    Z=rng.integers(0,p,(m+n,sp)); X=rng.integers(0,p,(n,q)); rows=[]
    for i in range(m):
        rows.extend(np.outer(V[i],Z[i]).ravel() for V in blocks)
    rows.extend(np.outer(X[i],Z[m+i]).ravel() for i in range(n))
    assert rank(rows,p)==q*sp
    print('LOCAL',k,B,q,p,'m',m,'sprime',sp,'rank',q*sp,flush=True)

def actual(k,B,q,p,seed):
    rng=np.random.default_rng(seed); m=k*q; A=(k+1)*q; C=k*(A+B-2); r=B*m; s=C-m
    X=rng.integers(0,p,(r,A)); Z=rng.integers(0,p,(r,C)); groups=[np.arange(g*m,(g+1)*m) for g in range(B)]; T=[[(g+h)%B for h in range(1,k+2)] for g in range(B)]
    XX=[]; ZZ=[]; v=rng.integers(0,p,(r,B));
    for g in range(B):
        mask=[j for j in range(B) if j not in T[g]]; v[np.ix_(groups[g],mask)]=0
        U=null(X[groups[g]],p); V=null(Z[groups[g]],p); assert U.shape[1]==q and V.shape[1]==s
        XX.append(X@U%p); ZZ.append(Z@V%p)
    d=B*q*s; rows=[]
    for j in range(B):
        for i in range(r):
            if i//m==j: continue
            row=np.zeros(d,dtype=np.int64); row[j*q*s:(j+1)*q*s]=np.outer(XX[j][i],ZZ[j][i]).ravel()%p; rows.append(row)
    for g in range(B):
        for i in groups[g]:
            for l in groups[g]:
                if i==l: continue
                row=np.zeros(d,dtype=np.int64)
                for j in T[g]: row[j*q*s:(j+1)*q*s]=(v[l,j]-v[i,j])*np.outer(XX[j][l],ZZ[j][i]).ravel()%p
                rows.append(row)
    assert len(rows)==d
    R=rank(rows,p); print('ACTUAL',A,B,C,'r',r,'prime',p,'rank',R,'/',d,flush=True); assert R==d

if __name__=='__main__':
    for p in (1009,1013):
        for k,B,q in [(2,5,7),(3,5,4),(3,6,7),(4,6,5),(4,7,7),(5,8,9)]:
            local(k,B,q,p,100*k+B+q+p)
        for k,B,q in [(2,5,7),(3,5,4)]: actual(k,B,q,p,7000+k+p)
    print('PASS',flush=True)
