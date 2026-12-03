"""Exact modular regression of the Hall/common-zero theorem.
Finite witnesses, not verification of the characteristic-zero incidence proof.
"""
import itertools
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def rref(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p;h=0;piv=[]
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
    M=np.asarray(M,dtype=np.int64);R,P=rref(M,p);Q=[i for i in range(M.shape[1]) if i not in set(P)]
    N=np.zeros((M.shape[1],len(Q)),dtype=np.int64)
    if Q:
        N[Q,np.arange(len(Q))]=1
        if P:N[P,:]=-R[:len(P),Q]%p
    assert not np.any(M@N%p)
    return N

def rand_solution(M,v,p,rng):
    M=np.asarray(M,dtype=np.int64);v=np.asarray(v,dtype=np.int64)
    if not len(v):return rng.integers(0,p,M.shape[1],dtype=np.int64)
    R,P=rref(np.column_stack((M,v)),p)
    assert len(P)==len(v) and P[-1]<M.shape[1]
    x=rng.integers(0,p,M.shape[1],dtype=np.int64)
    x[P]=0;x[P]=(R[:len(P),-1]-R[:len(P),:-1]@x)%p
    assert np.array_equal(M@x%p,v%p)
    return x

class Span:
    def __init__(self,n,p):self.n=n;self.p=p;self.rows={}
    def residue(self,x):
        x=np.array(x,dtype=np.int64,copy=True)%self.p
        for j,v in sorted(self.rows.items()):
            if x[j]:x=(x-x[j]*v)%self.p
        return x
    def append(self,x):
        x=self.residue(x);nz=np.flatnonzero(x)
        if not len(nz):return False
        j=int(nz[0]);self.rows[j]=x*pow(int(x[j]),-1,self.p)%self.p;return True
    def __len__(self):return len(self.rows)

def edges(g):return [(i,j) for j in g for i in g if i!=j]
def groups(ns):
    out=[];start=0
    for n in ns:out.append(list(range(start,start+n)));start+=n
    return out

def hall_ok(A):
    if A.shape[0]==0:return True
    if A.shape[1]<A.shape[0]:return False
    return np.count_nonzero(maximum_bipartite_matching(csr_matrix(A),perm_type='column')>=0)==A.shape[0]

def condition_graph(a,b,N,T,E,F,ds):
    K=sum(ds);own=np.repeat(np.arange(len(T)),ds);S=[]
    # None=column forced zero by own receiver. Full size a=unique, not freely variable.
    for t,tt in enumerate(T):
        sets=[]
        for j in range(b):
            if j in tt:sets.append(None);continue
            A=set(tt)|({j} if j<N else set())|{i for i,k in F+E[t] if k==j}
            assert len(A)<=a,(t,j,A,a)
            sets.append(frozenset(A))
        S.append(sets)
    free=np.array([[S[t][j] is not None and len(S[t][j])<a for j in range(b)] for t in own],dtype=np.int8)
    assert hall_ok(free)
    # Strict Hall is equivalent to a full matching after ANY one column deletion.
    for j in range(b):assert hall_ok(np.delete(free,j,axis=1))
    hs=set(A for row in S for A in row if A is not None and len(A)==a-1)
    for h in hs:
        A=np.array([[free[l,j] and S[t][j]!=h for j in range(b)] for l,t in enumerate(own)],dtype=np.int8)
        assert hall_ok(A),('boundary Hall',h)
    for v,tt in enumerate(T):
        # Anchor is first label of receiver; only non-own forms need to be independent.
        i=tt[0];A=np.array([[free[l,j] and i not in S[t][j] if S[t][j] is not None else 0 for j in range(b)] for l,t in enumerate(own)],dtype=np.int8)
        assert hall_ok(A[own!=v]),('anchor Hall',v)
    return own,S,hs

def case_data(case):
    a,b,r,ns,ms,ps,pure_counts,sel=case
    G=groups(ns+ms+ps);T=G[:len(ns)];sources=G[len(ns):len(ns)+len(ms)];pure=G[len(ns)+len(ms):]
    N=sum(ns+ms+ps);assert r>=N and b>=N
    E=[]
    for v,counts in enumerate(pure_counts):
        E.append([edge for g,k in zip(pure,counts) for edge in edges(g)[:k]])
    ds=[(a-n)*(b-n)-(r-n)-len(e) for n,e in zip(ns,E)]
    assert min(ds)>0
    F=[edge for g,k in zip(sources,sel) for edge in edges(g)[:k]]
    assert len(F)==sum(ds) and len(set(F))==len(F)
    return a,b,r,N,T,E,F,ds

def construct(case,p,seed):
    a,b,r,N,T,E,F,ds=case_data(case);K=sum(ds);own,S,hs=condition_graph(a,b,N,T,E,F,ds)
    rng=np.random.default_rng(seed);nodes=rng.choice(np.arange(1,p),size=N,replace=False)
    X0=np.column_stack([np.array([pow(int(t),j,p) for t in nodes],dtype=np.int64) for j in range(a)])
    Y0=np.eye(b,dtype=np.int64)[:N]
    # Try independent affine coefficients of the forms satisfying all prescribed evaluations.
    for attempt in range(1,21):
        H=np.zeros((K,a,b),dtype=np.int64)
        for l,t in enumerate(own):
            for j in range(b):
                A=S[t][j]
                if A is None:continue
                ids=sorted(A)
                v=[int((i,j)==F[l]) for i in ids]
                H[l,:,j]=rand_solution(X0[ids].reshape(-1,a),v,p,rng)
        I=np.array([np.einsum('la,a->l',H[:,:,j],X0[i]) for i,j in F])%p
        assert np.array_equal(I,np.eye(K,dtype=np.int64))
        if any(rank(np.einsum('lab,a->lb',H[own!=t],X0[T[t][0]])%p,p)!=K-ds[t] for t in range(len(T))):continue
        # A rank-full sample on each possible boundary hyperplane. This checks only
        # the specific samples; the codimension proof is in THEOREM.md.
        if any(rank(np.einsum('lab,a->lb',H,rng.integers(0,p,len(h),dtype=np.int64)@X0[sorted(h)]%p)%p,p)!=K for h in hs):continue
        break
    else:raise AssertionError('no coefficient witness')
    for l,t in enumerate(own):
        assert not np.any(X0[T[t]]@H[l]%p) and not np.any(H[l,:,T[t]]%p)
        assert not np.any(np.einsum('ia,ab,ib->i',X0,H[l],Y0)%p)
        assert all(X0[i]@H[l]@Y0[j]%p==0 for i,j in E[t])
    # Keep actual projected evaluation spans, then append rank-one common zeros.
    AX=[null(X0[t],p) for t in T];BY=[null(Y0[t],p) for t in T]
    B=[Span(A.shape[1]*C.shape[1],p) for A,C in zip(AX,BY)]
    for t,(A,C,tt,ee,bb) in enumerate(zip(AX,BY,T,E,B)):
        for i,j in [(i,i) for i in range(N) if i not in tt]+ee:
            assert bb.append(np.outer(X0[i]@A%p,Y0[j]@C%p).ravel())
        assert len(bb)==N-len(tt)+len(ee)
    X=list(X0);Y=list(Y0);reject=0
    while len(X)<r:
        assert reject<20000,('extension failure',len(X),r,p,case)
        x=rng.integers(0,p,a,dtype=np.int64);M=np.einsum('lab,a->lb',H,x)%p;Z=null(M,p)
        if Z.shape[1]!=b-K:reject+=1;continue
        y=Z@rng.integers(0,p,Z.shape[1],dtype=np.int64)%p
        assert not np.any(M@y%p)
        row=[np.outer(x@A%p,y@C%p).ravel() for A,C in zip(AX,BY)]
        if not all(np.any(bb.residue(v)) for bb,v in zip(B,row)):reject+=1;continue
        for bb,v in zip(B,row):assert bb.append(v)
        X.append(x);Y.append(y)
    X=np.array(X);Y=np.array(Y)
    assert rank(np.einsum('ia,ib->iab',X,Y).reshape(r,-1),p)==r
    # Independent actual kernel recomputation, including original W dimension.
    Vs=[]
    for t,(A,C,ee,tt,d) in enumerate(zip(AX,BY,E,T,ds)):
        Xq=X@A%p;Yq=Y@C%p
        diag=np.einsum('ia,ib->iab',Xq,Yq).reshape(r,-1)
        assert rank(diag,p)==r-len(tt)
        extra=np.array([np.outer(Xq[i],Yq[j]).ravel() for i,j in ee],dtype=np.int64).reshape(len(ee),diag.shape[1])
        W=null(np.vstack((diag,extra)),p)
        assert W.shape[1]==d
        Vs.append(np.array([np.outer(Xq[i],Yq[j]).ravel() for i,j in F],dtype=np.int64)@W%p)
    final=np.hstack(Vs);assert rank(final,p)==K
    print('LOCAL',dict(a=a,b=b,r=r,N=N,K=K,ds=ds,p=p,hyperplanes=len(hs),saturated=sum(A is not None and len(A)==a for row in S for A in row),attempt=attempt,rejections=reject,rank=rank(final,p)),flush=True)

if __name__=='__main__':
    cases=[
        (10,18,122,[2,2],[4,3],[],[[],[]],[12,4]),
        (6,12,39,[2,2],[3,3],[],[[],[]],[4,2]),
        (5,12,30,[2,2],[3,3],[],[[],[]],[2,2]),
        (8,16,54,[3,3],[3,3],[4],[[10],[10]],[4,4]),
        (9,16,95,[2,2,2],[4,3],[],[[],[],[]],[12,3]),
        (4,9,23,[1,1],[2,2],[],[[],[]],[2,2]),
    ]
    for k,case in enumerate(cases):
        for p in (1009,1013):construct(case,p,20261203+k*100+p)
    print('ALL_LOCAL_WITNESSES_PASSED',2*len(cases),flush=True)
