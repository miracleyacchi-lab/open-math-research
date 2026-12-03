"""Exact modular check of general one-axis surplus transfer. No floating ranks."""
import numpy as np
from numba import njit
@njit(cache=True)
def echelon(M,p,inv):
    n,m=M.shape; piv=np.empty(min(n,m),np.int64);k=0
    for j in range(m):
        if k==n: break
        i=k
        while i<n and M[i,j]==0:i+=1
        if i==n:continue
        if i!=k:
            for l in range(j,m): M[k,l],M[i,l]=M[i,l],M[k,l]
        v=inv[M[k,j]]
        for l in range(j,m): M[k,l]=M[k,l]*v%p
        for i in range(n):
            if i==k:continue
            v=M[i,j]
            if v:
                for l in range(j,m): M[i,l]=(M[i,l]-v*M[k,l])%p
        piv[k]=j;k+=1
    return M,piv[:k]
def rr(M,p):return echelon(np.array(M,dtype=np.int64,order='C',copy=True)%p,p,np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64))
def rank(M,p):return len(rr(M,p)[1])
def null(M,p):
    R,P=rr(M,p);n=R.shape[1];F=np.setdiff1d(np.arange(n),P);N=np.zeros((n,len(F)),np.int64);N[F,np.arange(len(F))]=1;N[P,:]=-R[:len(P),F]%p
    assert not np.any(M@N%p);return N

def factor_data(a,b,r,p,seed):
    rng=np.random.default_rng(seed);X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    S=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p;B=null(S,p);d=a*b-r;s=a+b-2
    assert B.shape[1]==d
    P=[];N=[]
    for i in range(r):
        C=np.vstack([np.kron(X[i],np.eye(b,dtype=np.int64)),np.kron(np.eye(a,dtype=np.int64),Y[i])])@B%p
        R,k=rr(C,p);assert len(k)==s
        P.append(R[:s]);N.append(null(R[:s],p))
    return X,Y,B,P,N

def reduced(P,Z,p):
    r,c=Z.shape;d=P[0].shape[1];s=P[0].shape[0]
    return (np.array(P)[:,:,None,:]*Z[:,None,:,None]).reshape(r*s,c*d)%p

def jac(X,Y,Z,p):
    r,a=X.shape;b=Y.shape[1];c=Z.shape[1];J=np.zeros((a,b,c,r*(a+b+c)),np.int64)
    for t,(x,y,z) in enumerate(zip(X,Y,Z)):
        o=t*(a+b+c)
        for i in range(a):J[i,:,:,o+i]=y[:,None]*z[None,:]%p
        for j in range(b):J[:,j,:,o+a+j]=x[:,None]*z[None,:]%p
        for k in range(c):J[:,:,k,o+a+b+k]=x[:,None]*y[None,:]%p
    return J.reshape(a*b*c,-1)

def projected(P,groups,W,p):
    d=P[0].shape[1];s=P[0].shape[0];c=len(groups);M=[];L=[]
    for G in groups:
        A=np.vstack([P[i] for i in G]) if G else np.zeros((0,d),np.int64)
        M.append(null(A,p));L.append(null(A.T,p))
    ro=np.cumsum([0]+[U.shape[1] for U in L]);co=np.cumsum([0]+[U.shape[1] for U in M]);R=np.zeros((ro[-1],co[-1]),np.int64)
    # Weighted sum of original quotient evaluation blocks, NOT independent edges.
    for g,G in enumerate(groups):
        if not L[g].shape[1]:continue
        Lg=L[g].T.reshape(L[g].shape[1],len(G),s)
        for h in range(c):
            if not M[h].shape[1]:continue
            C=np.zeros((L[g].shape[1],d),np.int64)
            for j,i in enumerate(G):C=(C+W[i,h]*(Lg[:,j,:]@P[i]%p))%p
            R[ro[g]:ro[g+1],co[h]:co[h+1]]=C@M[h]%p
    return R,M,L

def normal_check(a,b,r,p,seed):
    X,Y,B,P,N=factor_data(a,b,r,p,seed);d=a*b-r;q=d-(a+b-2)
    actual=rank(np.hstack(N[:3]),p);assert actual==min(d,3*q),(a,b,r,p,actual,d,q)
    return actual

def transfer_case(a,b,c,r,p,seed,full=False,tries=4):
    X,Y,B,P,N=factor_data(a,b,r,p,seed);d=a*b-r;s=a+b-2;m,t=divmod(r,c);sizes=[m]*(c-t)+[m+1]*t
    groups=[];k=0
    for g in sizes:groups.append(list(range(k,k+g)));k+=g
    Z0=np.zeros((r,c),np.int64)
    for h,G in enumerate(groups):Z0[G,h]=1
    Ds=[d-k*s+k*(k-1) for k in sizes];R0=sum(d-max(0,D) for D in Ds)
    delta=sum(max(0,D) for D in Ds);supply=sum(k*(k-1)+max(0,-D) for k,D in zip(sizes,Ds));pure=sum(k*(k-1) for k in sizes)
    assert supply-delta==r*(a+b+c-2)-a*b*c
    rng=np.random.default_rng(seed+99);best=-1
    for attempt in range(1,tries+1):
        W=rng.integers(0,p,(r,c),dtype=np.int64);W[Z0!=0]=0
        R,M,L=projected(P,groups,W,p);assert R.shape==(supply,delta)
        assert [A.shape[1] for A in M]==[max(0,D) for D in Ds]
        pr=rank(R,p)
        if pr>best:best=pr;BW=W.copy()
        if pr==min(supply,delta):break
    actual=None;eps=None
    if full or a*b*c<=1000:
        for e in (1,2,3):
            Z=(Z0+e*BW)%p;actual=rank(reduced(P,Z,p),p)+r*c;eps=e
            if actual>=r*c+R0+best:break
        assert actual>=r*c+R0+best
        if full:
            J=jac(X,Y,Z,p);assert rank(J,p)==actual
    print(f'TRANSFER {a} {b} {c} r={r} p={p} initial={r*c+R0}/{a*b*c} deficit={delta} pure={pure} surplus={supply-pure} projected={best}/{min(supply,delta)} attempt={attempt} actual={actual} eps={eps}',flush=True)
    return best==delta, best, delta, pure

# A direct independent explicit witness for three-normal sum, all prefix counts.
def prefix_pairs(a,b):
    # coordinate indices 0,1,2 are marks. Remaining columns/rows form outside sets.
    ex=np.eye(a,dtype=np.int64);ey=np.eye(b,dtype=np.int64);pairs=[];A=list(range(3,a));B=list(range(3,b));tail=[]
    for i in A:
        for j in B:pairs.append((ex[i],ey[j]))
    for v,w in zip(B[::2],B[1::2]):
        pairs.extend([(ex[0]+ex[1],ey[v]),(ex[1]+ex[2],ey[w]),(ex[2]+ex[0],ey[v]+ey[w])])
    for v,w in zip(A[::2],A[1::2]):
        pairs.extend([(ex[v],ey[0]+ey[1]),(ex[w],ey[1]+ey[2]),(ex[v]+ex[w],ey[2]+ey[0])])
    if len(A)%2 and len(B)%2:
        u=A[-1];v=B[-1]
        for i in range(3):pairs.append((ex[i]+ex[u],ey[v]+ey[(i+1)%3]))
    elif len(B)%2:
        pairs.append((ex[0]+ex[1],ey[B[-1]]));tail.append((ex[2],ey[B[-1]]))
    elif len(A)%2:
        pairs.append((ex[A[-1]],ey[0]+ey[1]));tail.append((ex[A[-1]],ey[2]))
    return pairs+tail

def prefix_check(a,b,p):
    # K0 basis: tuples (H1,H2,H3), sum zero, each Hi zero on row/col i, all mark diagonal cells zero.
    columns=[]
    for i in range(a):
        for j in range(b):
            if i==j and i<3:continue
            avail=[h for h in range(3) if h!=i and h!=j]
            for h in avail[1:]:
                z=np.zeros((3,a,b),np.int64);z[h,i,j]=1;z[avail[0],i,j]=-1;columns.append(z.ravel())
    K=np.array(columns,dtype=np.int64).T if columns else np.zeros((3*a*b,0),np.int64)
    k=2*(a-3)*(b-3)+3*(a+b-6);assert K.shape[1]==k
    P=prefix_pairs(a,b);assert len(P)==(k+1)//2
    rows=[]
    for t,(x,y) in enumerate(P,1):
        rows.extend(np.kron(np.eye(3,dtype=np.int64)[:2],(x[:,None]*y[None,:]).ravel()[None,:])@K%p)
        assert rank(np.array(rows),p)==min(2*t,k),(a,b,t,p,k)
    return len(P)

if __name__=='__main__':
    cases=[(4,4,4),(4,4,6),(4,6,11),(5,5,12),(5,7,7),(5,8,8),(6,6,6),(6,6,7),(6,6,14),(6,6,20),(6,7,22),(6,9,13),(6,10,10),(6,10,26),(7,7,9),(7,7,16),(7,8,13),(8,8,14),(8,9,39),(9,9,20),(3,3,3),(3,5,5)]
    total=0;wins=0;failures=[]
    for p in (1009,1013):
        n=0
        for a in range(3,9):
            for b in range(a,10):n+=prefix_check(a,b,p)
        print(f'EXPLICIT_THREE_NORMAL_PREFIX p={p} {n}',flush=True)
        for a,b in [(3,3),(4,4),(4,7),(5,6),(6,6),(7,8)]:
            for r in sorted(set([3,((a-1)*(b-1)+1)//2,(a-1)*(b-1)-1,(a-1)*(b-1)])):
                if r>=3:normal_check(a,b,r,p,701+p+a*b+r);total+=1
        for a,b,c in cases:
            D=a+b+c-2;r=(a*b*c+D-1)//D
            success,pr,delta,pure=transfer_case(a,b,c,r,p,80123+p+a*b*c,full=(a,b,c) in [(4,4,6),(6,6,14),(5,8,8),(6,9,13),(3,3,3),(3,5,5)])
            if success:wins+=1
            else:failures.append((a,b,c,p,pr,delta))
    print('GENERIC_THREE_NORMAL_CHECKS',total,'TRANSFER_FULL',wins,'FAILURES',failures,flush=True)
