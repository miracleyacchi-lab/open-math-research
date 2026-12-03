#!/usr/bin/env python3
"""Exact modular regressions of the global Gale and intersection identities.
Finite checks only; see THEOREM.md for characteristic-zero proofs.
"""
from itertools import combinations
import numpy as np

def cd(a,b):return -(-a//b)
def rref(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p
    n,m=A.shape;piv=[];i=0
    for j in range(m):
        if i==n:break
        nz=np.flatnonzero(A[i:,j])
        if len(nz)==0:continue
        l=i+int(nz[0]);A[[i,l]]=A[[l,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        coeff=A[:,j].copy();coeff[i]=0
        A[:,j:]=(A[:,j:]-coeff[:,None]*A[i,j:])%p
        piv.append(j);i+=1
    return A,piv
def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    A,piv=rref(M,p);m=A.shape[1];free=[j for j in range(m) if j not in set(piv)]
    K=np.zeros((m,len(free)),dtype=np.int64)
    for k,j in enumerate(free):
        K[j,k]=1
        if piv:K[piv,k]=-A[:len(piv),j]%p
    assert np.all((M@K)%p==0)
    return K

def jac(X,Y,Z):
    a=X.shape[1];b=Y.shape[1];c=Z.shape[1];cols=[]
    for x,y,z in zip(X,Y,Z):
        cols.extend(np.kron(np.kron(e,y),z) for e in np.eye(a,dtype=np.int64))
        cols.extend(np.kron(np.kron(x,e),z) for e in np.eye(b,dtype=np.int64))
        cols.extend(np.kron(np.kron(x,y),e) for e in np.eye(c,dtype=np.int64))
    return np.column_stack(cols)

def test_shape(a,b,c,p,seed):
    r=cd(a*b*c,a+b+c-2);d=a*b-r;s=a+b-2;h=r-c
    rng=np.random.default_rng(seed)
    for attempt in range(20):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);Z=rng.integers(0,p,(r,c),dtype=np.int64)
        P=np.array([np.kron(x,y) for x,y in zip(X,Y)])
        U=null(P,p);G=null(Z.T,p).T
        if U.shape[1]!=d or G.shape[0]!=h:continue
        conditions=[];Ns=[]
        for x,y in zip(X,Y):
            C=np.array([np.kron(x,e) for e in np.eye(b,dtype=np.int64)]+[np.kron(e,y) for e in np.eye(a,dtype=np.int64)])@U%p
            conditions.append(C);Ns.append(null(C,p))
        if any(N.shape[1]!=d-s for N in Ns):continue
        rng2=np.random.default_rng(seed+1000);subsets=[]
        for k in range(min(a,b)+1):
            if r<=8:subsets.extend(combinations(range(r),k))
            else:subsets.extend(tuple(sorted(rng2.choice(r,k,replace=False))) for _ in range(8))
        ok=True
        for I in subsets:
            C=np.vstack([conditions[i] for i in I]) if I else np.zeros((0,d),np.int64)
            expected=max(0,max(0,a-len(I))*max(0,b-len(I))-(r-len(I)))
            if d-rank(C,p)!=expected:ok=False;break
        if not ok:continue
        Phi=np.column_stack([np.kron(G[:,i,None],Ns[i]) for i in range(r)])%p
        cr=Phi.shape[1]-rank(Phi,p);J=jac(X,Y,Z)%p;rr=rank(J,p)
        assert a*b*c-rr==cr
        assert h*d-r*(d-s)==r*(a+b+c-2)-a*b*c
        print(f'GALE a,b,c={a,b,c} r={r} p={p} seed={seed} attempt={attempt+1} subset_checks={len(subsets)} J={J.shape} rank={rr} Phi={Phi.shape} kernel={cr}',flush=True)
        return len(subsets)
    raise RuntimeError(('generic finite-field specialization not obtained',a,b,c,p))

def arithmetic():
    total=tests=partition=max_gap=0
    for a in range(3,26):
        for b in range(a,46):
            B=(a-1)*(b-1);s=a+b-2
            for c in range(b,B+1):
                r=cd(a*b*c,s+c);d=a*b-r
                assert c<=r<=B+1
                for k in range(a):
                    D=max(0,(a-k)*(b-k)-(r-k))
                    assert c*D<=(r-k)*min(s,D),(a,b,c,r,k,D)
                    tests+=1
                for u,v,w in ((a,b,c),(a,c,b),(b,c,a)):
                    p=r-w+1
                    assert max(0,u-p)*max(0,v-p)<=w-1,(u,v,w,r)
                C=c+c%2;R=cd(a*b*C,s+C);D=a*b-R
                w=a*s//D;L=cd(C,w)
                assert 2<=w<=a and 2*L<=C<=w*L
                R1=min(B+1,R+cd((L-1)*s,s+C))
                if R1<B+1:
                    widths=[2]*L;left=C-2*L
                    for i in range(L):
                        add=min(left,w-2);widths[i]+=add;left-=add
                    assert left==0 and sum(widths)==C
                    marks=[cd(n*(a*b-R1),s) for n in widths]
                    assert all(n<=m<=a for n,m in zip(widths,marks))
                    assert sum(marks)<=R1
                    partition+=1
                max_gap=max(max_gap,R1-r);total+=1
    print('ARITHMETIC_FORMATS',total,'QUOTIENT_TESTS',tests,'RANK_ONE_ORIENTATIONS',3*total,'INTEGER_PARTITIONS',partition,'MAX_UPPER_GAP_IN_TEST_RANGE',max_gap,flush=True)

if __name__=='__main__':
    arithmetic();counts=0
    for p in (101,103):
        for i,abc in enumerate(((3,3,3),(3,5,5),(4,5,6),(5,6,8),(5,7,16),(6,6,6),(7,8,9))):
            counts+=test_shape(*abc,p,42000+i)
    print('GALE_IDENTITY_14_FORMAT_FIELD_TESTS_PASSED','SUBSETS',counts,flush=True)
