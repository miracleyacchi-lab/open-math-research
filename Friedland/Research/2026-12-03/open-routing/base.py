"""Exact modular checks of grouped normal elimination and gauge transfer.
Run python verify.py. Finite-field checks are not a general nondefectivity proof.
"""
import numpy as np
from math import ceil
from itertools import permutations
from scipy.optimize import linear_sum_assignment

def rref(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p; h=0;piv=[]
    for j in range(M.shape[1]):
        if h==M.shape[0]:break
        ix=np.flatnonzero(M[h:,j])
        if not len(ix):continue
        i=h+ix[0];M[[h,i]]=M[[i,h]];M[h]=M[h]*pow(int(M[h,j]),-1,p)%p
        v=M[:,j].copy();v[h]=0;ii=np.flatnonzero(v)
        M[ii]=(M[ii]-v[ii,None]*M[h])%p
        piv.append(j);h+=1
    return M,piv

def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    R,P=rref(M,p);Q=[i for i in range(M.shape[1]) if i not in set(P)]
    N=np.zeros((M.shape[1],len(Q)),dtype=np.int64)
    if Q:
        N[Q,np.arange(len(Q))]=1
        if P:N[P,:]=-R[:len(P),Q]%p
    assert not np.any(M@N%p)
    return N

def div(x,y):return -(-x//y)
def exp(a,b,c):return div(a*b*c,a+b+c-2)
def groups(r,c):
    m,t=divmod(r,c);return [m+1]*t+[m]*(c-t)
def qraw(a,b,r,m):return (a-m)*(b-m)-(r-m)
def transfer_gain(a,b,r,m,n):
    return min(max(0,qraw(a,b,r,n)),max(0,min(m,a-n)*min(m,b-n)-m))
def match(a,b,c,r):
    M=groups(r,c)
    W=np.array([[transfer_gain(a,b,r,m,n) if i!=j else -10**9 for j,n in enumerate(M)] for i,m in enumerate(M)],dtype=np.int64)
    i,j=linear_sum_assignment(W,maximize=True)
    return M,dict(zip(i,j)),sum(max(0,qraw(a,b,r,m)) for m in M)-int(W[i,j].sum())

def matrix_data(a,b,r,p,rng):
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    S=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)])
    V=null(S,p);d=a*b-r;s=a+b-2
    if V.shape[1]!=d:return None
    U=[]
    for x,y in zip(X,Y):
        T=np.vstack([np.kron(np.eye(a,dtype=np.int64),y.reshape(1,-1)),np.kron(x.reshape(1,-1),np.eye(b,dtype=np.int64))])@V%p
        _,P=rref(T.T,p)
        if len(P)!=min(s,d):return None
        U.append(T[P])
    return X,Y,V,U

def direct(X,Y,Z,p):
    a=X.shape[1];b=Y.shape[1];c=Z.shape[1]
    E=[np.eye(k,dtype=np.int64) for k in (a,b,c)]
    out=[]
    for x,y,z in zip(X,Y,Z):
        out.extend(np.einsum('i,j,k->ijk',e,y,z).ravel() for e in E[0])
        out.extend(np.einsum('i,j,k->ijk',x,e,z).ravel() for e in E[1])
        out.extend(np.einsum('i,j,k->ijk',x,y,e).ravel() for e in E[2])
    return rank(np.array(out).T,p)

def reduced(U,Z,p):
    return np.vstack([np.hstack([int(z)*u%p for z in row]) for u,row in zip(U,Z)])

def verify_one(a,b,c,r,p,seed,do_direct=True):
    rng=np.random.default_rng(seed);d=a*b-r;s=a+b-2
    assert d>=s and r<=a*b
    M,f,bound=match(a,b,c,r)
    G=np.repeat(np.arange(c),M);I=[np.flatnonzero(G==j) for j in range(c)]
    for attempt in range(20):
        data=matrix_data(a,b,r,p,rng)
        if data is None:continue
        X,Y,V,U=data
        P=[np.vstack([U[i] for i in ids]) for ids in I]
        W=[null(Q,p) for Q in P];L=[null(Q.T,p).T for Q in P]
        if any(w.shape[1]!=max(0,qraw(a,b,r,m)) for w,m in zip(W,M)):continue
        # Exact rank formula for each selected gauge transfer; generic for all pairs.
        checks=[]
        for g,h in f.items():
            vals=[np.outer(X[i],Y[j]).ravel()@V@W[h]%p for i in I[g] for j in I[g] if i!=j]
            R=np.array(vals,dtype=np.int64).reshape((len(vals),W[h].shape[1]))
            actual=rank(R,p);want=transfer_gain(a,b,r,M[g],M[h]);checks.append(actual==want)
        if all(checks):break
    else:raise AssertionError(('no generic sample',a,b,c,r,p))
    base=sum(w.shape[1] for w in W);sigma=r*s-c*d
    assert sum(l.shape[0] for l in L)-base==sigma
    Z0=np.eye(c,dtype=np.int64)[G];Q0=reduced(U,Z0,p)
    assert rank(Q0,p)==c*d-base
    # Disjoint gauge sources: perturb each group towards its assigned target.
    Z1=np.zeros_like(Z0)
    for g,h in f.items():Z1[I[g],h]=np.arange(1,M[g]+1)
    Q1=reduced(U,Z1,p)
    # Exact first derivative on direct-sum kernels and cokernels.
    D=np.block([[L[g]@np.vstack([Z1[i,h]*U[i] for i in I[g]])@W[h]%p for h in range(c)] for g in range(c)])
    k=rank(D,p);assert base-k<=bound
    best=max(rank((Q0+e*Q1)%p,p) for e in (1,2,3));assert best>=c*d-base+k
    # Acyclic donor -> sink (no other edges), exact elimination, including unused donor kernels.
    sinks=[j for j,w in enumerate(W) if w.shape[1]];donors=[j for j in range(c) if j not in sinks]
    Z2=Z0.copy();Z2[np.ix_(np.flatnonzero(np.isin(G,donors)),sinks)]=rng.integers(0,p,(sum(M[j] for j in donors),len(sinks)),dtype=np.int64)
    if sinks and donors:
        D2=np.block([[L[g]@np.vstack([Z2[i,h]*U[i] for i in I[g]])@W[h]%p for h in sinks] for g in donors]);k2=rank(D2,p)
    else:k2=0
    actual2=rank(reduced(U,Z2,p),p);assert actual2==c*d-base+k2
    # General arbitrary dense Z: eliminate base pivot columns using blockwise pivots, exact Schur complement.
    Z3=rng.integers(0,p,(r,c),dtype=np.int64);Q3=reduced(U,Z3,p)
    rowoff=np.cumsum([0]+[len(q) for q in P]);pivrow=[];pivcol=[]
    for g,A in enumerate(P):
        _,cc=rref(A,p);_,rr=rref(A[:,cc].T,p);pivrow.extend(rowoff[g]+j for j in rr);pivcol.extend(g*d+j for j in cc)
    R0=len(pivcol);assert R0==c*d-base
    def schur(Q):
        rows=[j for j in range(Q.shape[0]) if j not in set(pivrow)];cols=[j for j in range(Q.shape[1]) if j not in set(pivcol)]
        A=Q[np.ix_(pivrow,pivcol)];B=Q[np.ix_(pivrow,cols)];C=Q[np.ix_(rows,pivcol)];D=Q[np.ix_(rows,cols)]
        RR,pp=rref(np.hstack([A,B]),p)
        if pp[:R0]!=list(range(R0)):return None
        return (D-C@RR[:,R0:])%p
    # Nonzero pivot is guaranteed at Z0. Choose dense perturbation scalars until pivot holds.
    for e in (1,2,3,4,5):
        Z4=(Z0+e*Z3)%p;Q4=reduced(U,Z4,p);S=schur(Q4)
        if S is not None:break
    else:raise AssertionError('pivot failed')
    assert S.shape==(base+sigma,base)
    assert rank(Q4,p)==R0+rank(S,p)
    if do_direct:
        assert direct(X,Y,(Z0+Z1)%p,p)==r*c+rank(reduced(U,(Z0+Z1)%p,p),p)
        assert direct(X,Y,Z2,p)==r*c+actual2
        assert direct(X,Y,Z4,p)==r*c+rank(Q4,p)
    print(dict(shape=(a,b,c),r=r,p=p,base_defect=base,matching_bound=bound,first_order_rank=k,matching_literal_defect=c*d-best,donor_sink_defect=c*d-actual2,schur_shape=S.shape,schur_defect=base-rank(S,p),direct=do_direct),flush=True)
    return len(checks),int(do_direct)*3

if __name__=='__main__':
    cases=[(3,3,3),(3,5,5),(3,6,6),(4,4,4),(4,4,5),(4,4,6),(4,5,7),(5,5,5),(5,6,7),(5,8,9),(6,6,6),(6,7,10),(6,8,12),(7,8,9),(8,8,14),(9,10,10),(10,10,12)]
    # Larger cases use reduced matrices only; include under- and over-expected r.
    checks=literal=0
    for k,sh in enumerate(cases):
        a,b,c=sh;r=exp(*sh)
        for p in (101,103):
            x,y=verify_one(a,b,c,r,p,20261202+k*100+p,a*b*c<=600);checks+=x;literal+=y
    for sh,r in [((4,5,7),8),((4,5,7),10),((5,6,8),11),((5,6,8),13)]:
        for p in (101,103):
            x,y=verify_one(*sh,r,p,12345+p,True);checks+=x;literal+=y
    print('SUMMARY',dict(matrix_cases=2*(len(cases)+4),pair_gain_checks=checks,direct_jacobians=literal),flush=True)
