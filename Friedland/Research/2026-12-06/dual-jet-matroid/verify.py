import numpy as np
from math import gcd

def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    m,n=A.shape; piv=[]; k=0
    for j in range(n):
        nz=np.flatnonzero(A[k:,j])
        if not len(nz):continue
        i=k+nz[0]; A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        col=A[:,j].copy();col[k]=0
        A[:,j:]=(A[:,j:]-col[:,None]*A[k,j:])%p
        piv.append(j);k+=1
        if k==m:break
    return A,piv

def null(A,p):
    R,J=rref(A,p); n=R.shape[1]; K=[i for i in range(n) if i not in J]
    X=np.zeros((n,len(K)),dtype=np.int64);X[K,np.arange(len(K))]=1
    X[J,:]=-R[:len(J),K]%p
    return X

def rank(A,p):return len(rref(A,p)[1])

def check(a,b,c,r,s,L,t,ss,LL,p,seed):
    rng=np.random.default_rng(seed);S=a+b-2; D=a*b-r;h=r//D
    assert gcd(S,D)==1 and r*S==c*D and L*S-s*D==1
    assert ss+t*s==S and LL+t*L==D and ss*D-LL*S==t
    spec=[(ss,LL)]+[(s,L)]*t
    spec*=h
    assert sum(q for q,l in spec)==c and sum(l for q,l in spec)==r
    X=rng.integers(p,size=(r,a),dtype=np.int64);Y=rng.integers(p,size=(r,b),dtype=np.int64)
    E=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p;H=null(E,p)
    if H.shape[1]!=D:return None
    # Quotient coordinates: row basis of actual tangent equations on H.
    H3=H.reshape(a,b,D);Q=[]
    for x,y in zip(X,Y):
        A=np.concatenate([(H3*y[None,:,None]).sum(axis=1),(H3*x[:,None,None]).sum(axis=0)],axis=0)%p
        _,idx=rref(A.T,p);Q.append(A[idx])
        if len(idx)!=S:return None
    blocks=[];off=0
    for q,l in spec:
        inds=list(range(off,off+l));off+=l
        z=rng.integers(p,size=(l,q),dtype=np.int64)
        M=np.concatenate([(z[j,None,:,None]*Q[i][:,None,:]).reshape(S,q*D)%p for j,i in enumerate(inds)],axis=0)
        U=null(M,p);W=null(M.T,p).T
        if U.shape[1]!=max(0,q*D-l*S) or W.shape[0]!=max(0,l*S-q*D):return None
        blocks.append((q,inds,z,U,W))
    sources=[v for v in blocks if v[3].shape[1]]; sinks=[v for v in blocks if v[4].shape[0]]
    assert all(v[4].shape[0]==1 for v in sinks)
    n=sum(v[3].shape[1] for v in sources);assert n==len(sinks)==h*t
    # Actual off-block z variations independently chosen for each (sink,source).
    J=[];row_spaces=[]
    for _,inds,z,_,W in sinks:
        parts=[];spaces=[]; w=W.reshape(len(inds),S)
        for q,_,_,U,_ in sources:
            u=U.reshape(q,D,-1)
            # Each row generator is the evaluation of one actual v_ij coordinate.
            rows=np.concatenate([np.einsum('d,qdh->qh',w[j]@Q[i]%p,u)%p for j,i in enumerate(inds)],axis=0)
            parts.append(rng.integers(p,size=len(rows),dtype=np.int64)@rows%p)
            spaces.append(rows)
        J.append(np.concatenate(parts));row_spaces.append(spaces)
    # Uniform receiver type: verify joint row-space span separately on every source.
    dims=[v[3].shape[1] for v in sources]
    totals=[rank(np.concatenate([rows[j] for rows in row_spaces],axis=0),p) for j in range(len(sources))]
    if totals!=dims:return None
    J=np.array(J);rr=rank(J,p)
    if rr!=n:return None
    return n,totals

CASES=[(6,11,30,44,2,3,6,3,4),(7,12,34,56,3,5,5,2,3),(7,12,51,63,4,5,3,5,6),(6,19,46,76,3,5,7,2,3),(10,10,54,75,5,7,3,3,4),(5,24,54,80,2,3,12,3,4)]
if __name__=='__main__':
    for p in [1009,1013]:
        for i,(a,b,c,r,s,L,t,ss,LL) in enumerate(CASES):
            for j in range(10):
                n=check(a,b,c,r,s,L,t,ss,LL,p,12345+100*i+j)
                if n is not None:break
            assert n is not None,(p,a,b,c)
            n,totals=n
            print(f'GF({p}) ({a},{b},{c}) r={r}: kernel/cokernel={n}, jet_rank={n}, joint_source_spans={totals}, attempt={j+1}',flush=True)
    print('ALL_EXACT_JETS_VERIFIED')
