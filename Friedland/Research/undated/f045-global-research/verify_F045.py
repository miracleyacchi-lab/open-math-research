#!/usr/bin/env python3
"""Exact F045 regressions. Universal statements have separate mathematical proofs."""
import itertools as it
import numpy as np
from matrix_helpers import rref,rank,null,jac

def gale(N,G,p):
    return np.column_stack([np.kron(G[:,i,None],N[i]) for i in range(len(N))])%p

def audit_abstract(d,p):
    x=np.arange(1,d+1,dtype=np.int64)
    A=np.array([[pow(int(i+j),-1,p) for j in x] for i in x],dtype=np.int64)
    I=np.eye(d,dtype=np.int64);N=[np.column_stack((I[:,i],A[:,i])) for i in range(d)]
    T=np.diag(x);M=np.block([[I,A],[T,A@T]])%p;C=(A@T-T@A)%p
    assert rank(C,p)==d-1 and rank(M,p)==2*d-1
    count=0
    for mask in range(1,1<<d):
        ix=[i for i in range(d) if mask>>i&1]
        assert rank(np.column_stack([N[i] for i in ix]),p)==min(d,2*len(ix));count+=1
    rng=np.random.default_rng(450000+d+p)
    for att in range(1,101):
        l=rng.integers(1,p,d,dtype=np.int64)
        B=(np.diag(A@l)-A@np.diag(l))%p
        if rank(B,p)==d-1 and np.all(np.any(B,axis=0)):break
    else:raise AssertionError('section')
    assert not np.any(l@B%p) and not np.any(B@np.ones(d,dtype=np.int64)%p)
    for j in range(d):assert rank(np.delete(B,j,axis=1),p)==d-1
    kernel=null(C,p);assert kernel.shape[1]==1 and np.all(kernel)
    Ap=A.copy();Ap[0,1]=(Ap[0,1]+1)%p
    assert rank(np.block([[I,Ap],[T,Ap@T]])%p,p)==2*d
    cyc=np.zeros((d,d),dtype=np.int64)
    for i in range(d):
        j=(i+1)%d
        cyc[i,j]=pow(int(x[j]-x[i])%p,-1,p);cyc[j,i]=cyc[i,j]
    Cc=(cyc@T-T@cyc)%p
    assert rank(Cc,p)==d-1 and not np.any(Cc@np.ones(d,dtype=np.int64)%p)
    W=(cyc-np.diag(cyc@np.ones(d,dtype=np.int64)))%p
    assert rank(W,p)==d-2 and not np.any(W@x%p)
    print(f'ABSTRACT d={d} p={p} subset_checks={count} symmetric_rank={2*d-1}/{2*d} asymmetric_rank={2*d}/{2*d} section_rank={d-1} cycle_W={d-2}',flush=True)
    return count

def subspaces_rref(d,w,p):
    for piv in it.combinations(range(d),w):
        free=[j for j in range(d) if j not in piv]
        slots=[(i,k) for i,pi in enumerate(piv) for k,j in enumerate(free) if j>pi]
        count=p**len(slots)
        for start in range(0,count,50000):
            ids=np.arange(start,min(count,start+50000),dtype=np.int64)
            R=np.zeros((len(ids),w,len(free)),dtype=np.int64)
            for l,(i,k) in enumerate(slots):R[:,i,k]=ids//(p**l)%p
            yield piv,free,R

def hall_all(A,p):
    d=A.shape[0]; I=np.eye(d,dtype=np.int64); N=np.stack([np.column_stack((I[:,i],A[:,i])) for i in range(d)])
    count=0;worst=0
    for w in range(d+1):
        for piv,free,R in subspaces_rref(d,w,p):
            projected=(N[:,free,:][None,:,:,:]-np.einsum('nwf,iwk->nifk',R,N[:,list(piv),:]))%p
            nonzero=np.any(projected,axis=(2,3));two=np.zeros(nonzero.shape,dtype=bool)
            for j,k in it.combinations(range(len(free)),2):
                two|=(projected[:,:,j,0]*projected[:,:,k,1]-projected[:,:,j,1]*projected[:,:,k,0])%p!=0
            sums=(2-nonzero.astype(int)-two.astype(int)).sum(axis=1)
            worst=max(worst,int(np.max(sums-2*w)));count+=len(R)
    return count,worst

def finite_hall_search():
    d=5;p=5;rng=np.random.default_rng(45123)
    for att in range(1,41):
        A=np.zeros((d,d),dtype=np.int64)
        for i in range(d):
            for j in range(i+1,d):A[i,j]=A[j,i]=rng.integers(1,p)
        cnt,ex=hall_all(A,p)
        print(f'FINITE_HALL attempt={att} subspaces={cnt} max_excess={ex}',flush=True)
        if ex==0:
            print('FINITE_HALL_WITNESS',A.tolist(),flush=True);return cnt,att
    print('FINITE_HALL_NO_WITNESS_IN_SAMPLE',flush=True);return 0,40

def rs(nodes,n,p):return np.array([[pow(int(t),j,p) for j in range(n)] for t in nodes],dtype=np.int64)

def audit_sync(a,b,c,p,seed):
    D=a+b+c-2;r=(a*b*c+D-1)//D; rng=np.random.default_rng(seed)
    nodes=np.arange(1,r+1,dtype=np.int64);X=rs(nodes,a,p);Y=rs(nodes,b,p)
    Z=rng.integers(0,p,(r,c),dtype=np.int64)
    rr=rank(jac(X,Y,Z,p),p);bound=(a-1)*(b-1)*c-r*(a+b-3)
    assert a*b*c-rr>=max(0,bound) and bound>0
    print(f'SYNC {a}x{b}x{c} r={r} p={p} rank={rr}/{a*b*c} corank_lower={bound}',flush=True)

def actual(a,b,c,r,p,seed):
    rng=np.random.default_rng(seed);d=a*b-r;q=(a-1)*(b-1)+1-r;h=r-c
    for att in range(1,50):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);Z=rng.integers(0,p,(r,c),dtype=np.int64)
        if rank(X,p)!=a or rank(Y,p)!=b or rank(Z,p)!=c:continue
        V=null((X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p,p)
        if V.shape[1]!=d:continue
        Ns=[]
        for i in range(r):
            R=np.vstack((np.kron(X[i],np.eye(b,dtype=np.int64)),np.kron(np.eye(a,dtype=np.int64),Y[i])))%p
            Ns.append(null(R@V%p,p))
        if all(N.shape[1]==q for N in Ns):break
    else:raise AssertionError('generic normals')
    G=null(Z.T,p).T
    Phi=gale(Ns,G,p);Us=[null(N.T,p) for N in Ns];Psi=gale(Us,Z.T,p)
    K=null(Phi,p);L=null(Phi.T,p);Kdual=null(Psi,p)
    W=np.column_stack([N@K[i*q:(i+1)*q] for i,N in enumerate(Ns)])%p
    s=d-q
    UU=np.column_stack([U@Kdual[i*s:(i+1)*s] for i,U in enumerate(Us)])%p
    assert Kdual.shape[1]==L.shape[1]
    assert not np.any(W.T@UU%p)
    assert rank(Phi,p)-rank(Psi,p)==r*q-c*d
    rows=[]
    for t in range(r):
        for i in range(r):
            rows.extend((np.kron(np.kron(X[i],Y[t]),Z[t]),np.kron(np.kron(X[t],Y[i]),Z[t]),np.kron(np.kron(X[t],Y[t]),Z[i])))
    cr=rank(np.array(rows,dtype=np.int64),p);jr=rank(jac(X,Y,Z,p),p)
    assert cr==jr==a*b*c-K.shape[1]
    print(f'ACTUAL {a}x{b}x{c} r={r} p={p} J={jr} code={cr} delta={K.shape[1]} Delta={Kdual.shape[1]} W={rank(W,p)} U={rank(UU,p)}',flush=True)

if __name__=='__main__':
    total=0
    for p in (101,103):
        for d in (5,7,9,11):total+=audit_abstract(d,p)
    print('ABSTRACT_SUBSETS_TOTAL',total,flush=True)
    finite_hall_search()
    for p in (101,103):
        for i,case in enumerate(((4,4,4),(4,4,5),(4,5,5),(5,5,5),(5,7,11),(5,7,16))):audit_sync(*case,p,45200+i)
        for i,case in enumerate(((3,3,3,4),(3,5,5,7),(4,4,4,7),(4,4,5,8),(4,5,6,10),(5,6,8,15),(5,7,11,19))):actual(*case,p,45300+i)
    print('ALL_F045_MATRIX_CHECKS_PASSED',flush=True)
