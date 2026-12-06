"""Mixed rectangular row-jet certificates, exact prime-field arithmetic.
Run OPENBLAS_NUM_THREADS=1 python -u check.py.
"""
import numpy as np
import networkx as nx
from numba import njit
from collections import Counter

@njit(cache=True)
def rr(A,p):
    A=A.copy()%p; m,n=A.shape; i=0
    piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        k=i
        while k<m and A[k,j]==0:k+=1
        if k==m:continue
        tmp=A[i].copy();A[i]=A[k];A[k]=tmp
        a=A[i,j]; inv=1;e=p-2
        while e:
            if e%2:inv=inv*a%p
            a=a*a%p;e//=2
        A[i,j:]=A[i,j:]*inv%p
        for k in range(m):
            if k!=i and A[k,j]:A[k,j:]=(A[k,j:]-A[k,j]*A[i,j:])%p
        piv[i]=j;i+=1
        if i==m:break
    return A,piv[:i]

def rank(A,p):return len(rr(np.ascontiguousarray(A,dtype=np.int64),p)[1])
def null(A,p):
    B,P=rr(np.ascontiguousarray(A,dtype=np.int64),p);J=np.setdiff1d(np.arange(B.shape[1]),P)
    C=np.zeros((B.shape[1],len(J)),np.int64);C[J,np.arange(len(J))]=1
    if len(P):C[P,:]=-B[:len(P),J]%p
    return C

def fullrank_certificate(X,Y,Z,p,require_dims=True):
    r,u=X.shape;v=Y.shape[1];m,k=Z.shape;l=m+k;S=u+v-2;d=u*v-S-r
    H=null(np.einsum('ri,rj->rij',X,Y).reshape(r,u*v),p)
    if H.shape[1]!=S+d:return False
    K=[];Q=[]
    for i in range(l):
        idx=list(range(i*v,(i+1)*v))+list(range(i,u*v,v));A=H[idx,:]
        K.append(null(A,p));Q.append(A)
    if require_dims and any(A.shape[1]!=d for A in K):return False
    M=np.vstack([np.hstack([Z[h,a]*(Q[m+a]@K[h]%p)%p for h in range(m)]) for a in range(k)])
    return rank(M,p)==sum(A.shape[1] for A in K[:m])

def random_certificate(m,k,a,b,p,rng):
    l=m+k;u=l+a;v=l+b;S=u+v-2;d=k*S//m;r=u*v-S-d
    X=rng.integers(0,p,(r,u));Y=rng.integers(0,p,(r,v));X[:l]=np.eye(u,dtype=np.int64)[:l];Y[:l]=np.eye(v,dtype=np.int64)[:l]
    Z=rng.integers(0,p,(m,k))
    return fullrank_certificate(X,Y,Z,p)

def flow(m,k,a,b):
    l=m+k;assert l>=11 and 0<=a<=b and a+b<m
    u,v=l+a,l+b;S=u+v-2;d=k*S//m
    T=S+d-2*a; h=[T//l+int(i<T%l) for i in range(l)]
    r=[v-1-x for x in h];D=[(m-1)*x-(l-1) for x in h]+[m-k]*a
    assert min(h)>=2 and max(h)<=5 and max(h)-2<=k and min(r)>=max(h) and min(D)>=0
    assert sum(r)-sum(D)==k*S-m*d
    G=nx.DiGraph();G.add_node('s');G.add_node('t')
    for i in range(l):
        G.add_edge('s',('a',i),capacity=r[i])
        for j in range(u):
            if i!=j:G.add_edge(('a',i),('b',j),capacity=h[j]-1 if j<l else 1)
    for j in range(u):G.add_edge(('b',j),'t',capacity=D[j])
    value,F=nx.maximum_flow(G,'s','t');assert value==sum(D),(m,k,a,b,h,value,sum(D))
    return h,r,D,[[F[('a',i)].get(('b',j),0) for j in range(u)] for i in range(l)]

def jet_construct(m,k,a,b,p,rng,literal=False):
    l=m+k;u,v=l+a,l+b;S=u+v-2;d=k*S//m;h,r,D,f=flow(m,k,a,b)
    gamma=np.vstack([np.eye(m,dtype=np.int64),rng.integers(0,p,(k,m))])
    # A full-spark witness is enough; random covectors may fail finitely many minors.
    W=[];H=[];idx=[]
    for i in range(u):
        cols=[j for j in range(v) if j!=i] if i<l else list(range(l))
        count=r[i] if i<l else l-2
        Y=rng.integers(0,p,(count,len(cols)));W.append(Y);H.append(null(Y,p));idx.append(cols)
        if H[-1].shape[1]!=(h[i] if i<l else 2):return False
    for j in range(u):
        B=null(gamma[j:j+1],p) if j<l else np.eye(m,dtype=np.int64)
        g=gamma@B%p;rows=[]
        for i in range(l):
            if i!=j:rows.append(np.kron(g[i],H[j][idx[j].index(i)]))
        for i in range(l):
            if i==j:continue
            for s in range(sum(f[i][:j]),sum(f[i][:j+1])):
                y=np.zeros(v,dtype=np.int64);y[idx[i]]=W[i][s]
                vv=y[idx[j]]@H[j]%p;rows.append(np.kron(g[i],vv))
        A=np.array(rows);width=(m-1)*h[j] if j<l else 2*m
        assert A.shape==(width,width)
        if rank(A,p)!=width:return False
    if not literal:return True
    # Actual rank-one pairs at nonzero first-factor perturbation.
    X=[];Y=[];eu=np.eye(u,dtype=np.int64);ev=np.eye(v,dtype=np.int64)
    for i in range(l):X.append(eu[i]);Y.append(ev[i])
    for i in range(u):
        targets=[j for j in range(u) for _ in range(f[i][j])] if i<l else []
        for s,w in enumerate(W[i]):
            x=eu[i].copy()
            if s<len(targets):x[targets[s]]=7
            y=np.zeros(v,np.int64);y[idx[i]]=w;X.append(x);Y.append(y)
    for i in range(l,u):
        for j in range(l,v):X.append(eu[i]);Y.append(ev[j])
    X,Y=np.array(X),np.array(Y);assert len(X)==u*v-S-d
    if not fullrank_certificate(X,Y,gamma[m:].T,p,require_dims=False):return False
    # The explicit perturbation can have larger K_i at a nongeneric point.
    # Full injection itself is open in the full linear equations.
    # Verify a further finite generic perturbation, keeping the anchors fixed.
    X2=X.copy();Y2=Y.copy()
    X2[l:]=(X[l:]+11*rng.integers(0,p,X[l:].shape))%p
    Y2[l:]=(Y[l:]+11*rng.integers(0,p,Y[l:].shape))%p
    return fullrank_certificate(X2,Y2,gamma[m:].T,p)

def arithmetic_scan():
    # Count prior initial-carry criterion vs new theorem for all bounded mixed bases.
    total=carry=0;ex=[]
    for l in range(3,41):
        for k in range(1,(l-1)//2+1):
            m=l-k
            for a in range((m-1)//2+1):
                for b in range(a,m-a):
                    S0=2*l-2;A=a+b
                    total+=1
                    prev=any(k*(S0+z)//m+k*(A-z)//m==k*(S0+A)//m for z in range(b+1))
                    if not prev:
                        carry+=1
                        if len(ex)<8:ex.append((m,k,l+a,l+b,k*(S0+A)//m))
    print('mixed base arithmetic l<=40:',total,'previous carry gaps:',carry,'examples:',ex,flush=True)

if __name__=='__main__':
    arithmetic_scan()
    for p in (1009,1013):
        rng=np.random.default_rng(20261206+p);C=Counter()
        for l in range(3,11):
            for k in range(1,(l-1)//2+1):
                m=l-k
                for a in range(1,(m-1)//2+1):
                    for b in range(a,m-a):
                        for attempt in range(1,9):
                            if random_certificate(m,k,a,b,p,rng):break
                        else:raise RuntimeError(('small mixed base failed',p,m,k,a,b))
                        C['small_mixed_bases']+=1;C['small_attempts']+=attempt
        print('GF',p,dict(C),flush=True)
        cases=[(10,1,1,1),(10,1,4,5),(9,2,3,5),(8,3,2,5),(7,4,3,3),(6,5,2,3),(12,11,4,7),(20,3,8,11),(30,1,14,15),(25,24,12,12)]
        for m,k,a,b in cases:
            for attempt in range(1,9):
                if jet_construct(m,k,a,b,p,rng,literal=False):break
            else:raise RuntimeError(('jet failed',p,m,k,a,b))
            C['jet_cases']+=1;C['jet_attempts']+=attempt
        # independently re-generate actual finite perturbation for manageable cases
        for m,k,a,b in cases[:6]:
            for attempt in range(1,9):
                if jet_construct(m,k,a,b,p,rng,literal=True):break
            else:raise RuntimeError(('literal mixed perturbation failed',p,m,k,a,b))
            C['actual_perturbed_cases']+=1;C['actual_attempts']+=attempt
        print('GF',p,'final',dict(C),flush=True)
    count=0
    for l in range(11,31):
        for k in range(1,(l-1)//2+1):
            m=l-k
            for a,b in sorted({(0,0),(0,m-1),(1,m-2),((m-1)//2,m-1-(m-1)//2),(1,1)}):
                if a<=b and a+b<m:flow(m,k,a,b);count+=1
    print('bounded mixed integral flow checks',count,'PASS',flush=True)
