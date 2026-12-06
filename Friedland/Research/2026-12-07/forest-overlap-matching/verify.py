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

def witness(q,qs,e,d,n,p,seed):
    # e=sum(qs)-m; negative e is complementary dimensions.
    k=len(qs); m=sum(qs)-e; rng=np.random.default_rng(seed)
    while True:
        M=rng.integers(0,p,(m,m))
        if rank(M,p)==m and np.all(M): break
    inds=[[] for _ in qs]; pos=0
    if e>=0:
        assert 0<=e<=k-1 and min(qs)>=q>=2
        for h in range(e):
            inds[h].append(pos); inds[h+1].append(pos); pos+=1
    for h in range(k):
        while len(inds[h])<qs[h]: inds[h].append(pos); pos+=1
    assert pos==sum(qs)-max(e,0)
    Mh=[M[:,idx] for idx in inds]
    Bs=[rng.integers(0,p,(qh,q)) for qh in qs]
    J=sum(V@B for V,B in zip(Mh,Bs))%p
    tau=min(q,max(-e,0)); C=np.zeros((max(-e,0),q),dtype=np.int64)
    C[:tau,:tau]=np.eye(tau,dtype=np.int64)
    if e<0: J=(J+M[:,pos:]@C)%p
    assert rank(J,p)==q
    assert all(rank(np.concatenate([J,V],axis=1),p)==q+qh for V,qh in zip(Mh,qs))
    if e>=0:
        groups=[list(range(e+1))]+[[h] for h in range(e+1,k)]
        Es=[sum(Mh[h]@Bs[h] for h in group)%p for group in groups]
        kap=min(q,k-e); R=min(q*d,kap*m)
    else:
        Es=[V@B%p for V,B in zip(Mh,Bs)]
        kap=min(k,q-tau); R=tau*min(m,d)+min((q-tau)*d,kap*m)
    # Test entire virtual kernel with all diagonals, not just projected rank.
    blocks=[J,*Mh]; widths=[q,*qs]; offsets=np.cumsum([0]+widths)
    for i in range(m):
        rows=np.zeros((m+k+1,offsets[-1]),dtype=np.int64)
        rows[:m]=np.concatenate(blocks,axis=1)
        for h,V in enumerate(blocks): rows[m+h,offsets[h]:offsets[h+1]]=V[i]
        N=null(rows,p); E=np.concatenate([C,np.stack([V[i] for V in Es])],axis=0)
        assert rank(E,p)==tau+kap and N.shape[1]==q-tau-kap
        assert rank(N[:q],p)==N.shape[1] and np.all(E@N[:q]%p==0)
    Z=rng.integers(0,p,(m+n,d)); X=rng.integers(0,p,(n,q)); rows=[]
    for i in range(m):
        rows.extend(np.outer(v,Z[i]).ravel() for v in C)
        rows.extend(np.outer(V[i],Z[i]).ravel() for V in Es)
    assert rank(np.array(rows).reshape(len(rows),q*d),p)==R
    rows.extend(np.outer(X[i],Z[m+i]).ravel() for i in range(n))
    assert rank(np.array(rows).reshape(len(rows),q*d),p)==min(q*d,R+n)
    print('LOCAL',q,qs,'e',e,'m,d,n',m,d,n,'prime',p,'source',R,'rank',min(q*d,R+n),'/',q*d,flush=True)

def actual(A,B,C,k,p,seed):
    # Literal actual augmented limit, with random original x,z,v, no virtual matrices.
    r=(A*B*C+A+B+C-3)//(A+B+C-2); assert r%B==0
    m=r//B; q=A-m;s=C-m; rng=np.random.default_rng(seed)
    X=rng.integers(0,p,(r,A)); Z=rng.integers(0,p,(r,C)); groups=[np.arange(g*m,(g+1)*m) for g in range(B)]; T=[[(g+h)%B for h in range(1,k+2)] for g in range(B)]
    XX=[]; ZZ=[]; v=rng.integers(0,p,(r,B))
    for g in range(B):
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
    R=rank(rows,p); print('ACTUAL',A,B,C,'r',r,'k',k,'prime',p,'rank',R,'/',d,flush=True); return R==d

if __name__=='__main__':
    for p in (1009,1013):
        cases=[(2,[2]*3,1,10,0),(3,[3]*3,2,7,14),(3,[3,4,5,3],3,12,24),(5,[5,6,7],1,9,10),(4,[4]*2,-1,9,9),(3,[3,4],-2,11,3),(4,[4,5,6],-5,22,8),(4,[4,5,6],-1,8,0)]
        for i,(q,qs,e,d,n) in enumerate(cases): witness(q,qs,e,d,n,p,10000+p+i)
        for i,(A,B,C,k) in enumerate([(7,5,24,3),(7,7,30,3),(10,7,35,3),(13,5,36,2),(14,6,45,2)]):
            for retry in range(5):
                if actual(A,B,C,k,p,7000+p+i+100*retry): break
            else: raise AssertionError('no full rank witness in five attempts')
    print('PASS',flush=True)
