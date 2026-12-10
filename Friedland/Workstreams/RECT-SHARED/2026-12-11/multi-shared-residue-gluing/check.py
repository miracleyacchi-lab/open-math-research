import numpy as np
PRIMES=(1009,1013)
def rank(M,p):
    M=np.array(M,dtype=np.int64)%p
    k=0
    for j in range(M.shape[1]):
        ids=np.flatnonzero(M[k:,j])
        if not ids.size: continue
        i=int(ids[0])+k
        M[[k,i]]=M[[i,k]]
        M[k,j:]=M[k,j:]*pow(int(M[k,j]),-1,p)%p
        ids=np.flatnonzero(M[k+1:,j])+k+1
        M[ids,j:]=(M[ids,j:]-M[ids,j,None]*M[k,j:])%p
        k+=1
        if k==M.shape[0]:break
    return k
def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def matrix(a,b,c,xyz):
    cols=[]
    A,B,C=[np.eye(k,dtype=np.int64) for k in (a,b,c)]
    for x,y,z in xyz:
        cols.extend(tensor(u,y,z) for u in A)
        cols.extend(tensor(x,v,z) for v in B)
        cols.extend(tensor(x,y,w) for w in C)
    return np.array(cols,dtype=np.int64).T
def diagonal(a,p,q,e,d,n,h):
    b,c=p+e,q+d
    rng=np.random.default_rng(20261211+100003*a+1009*p+101*q+31*e+17*d)
    xyz=[]
    for i in range(n+h):
        x=rng.integers(1,1000,a,dtype=np.int64)
        y=rng.integers(1,1000,b,dtype=np.int64)
        z=rng.integers(1,1000,c,dtype=np.int64)
        if i<h:y[e:]=0;z[d:]=0
        xyz.append((x,y,z))
    return matrix(a,b,c,xyz)
def cross(a,p,q,n):
    rng=np.random.default_rng(3220261211+100003*a+1009*p+101*q)
    cols=[]
    for _ in range(n):
        x=rng.integers(1,1000,a,dtype=np.int64); y=rng.integers(1,1000,p,dtype=np.int64)
        cols.extend(tensor(x,y,w) for w in np.eye(q,dtype=np.int64))
    for _ in range(n):
        x=rng.integers(1,1000,a,dtype=np.int64); z=rng.integers(1,1000,q,dtype=np.int64)
        cols.extend(tensor(x,v,z) for v in np.eye(p,dtype=np.int64))
    return np.array(cols,dtype=np.int64).T
def arithmetic(a,p,q,e,d,n,h):
    Q=p+q;D=e+d+a-2;K=a*(p*p*d+q*q*e-p*q*(a-2))
    assert n*Q==a*p*q
    assert (h-1)*Q*Q<=K<=h*Q*Q
    assert (h-1)*Q*(Q+D)<K+a*e*d*Q<=h*Q*(Q+D)
def check(label,M):
    R=[rank(M,P) for P in PRIMES]
    print(label,M.shape,R,flush=True)
    assert R==[M.shape[0],M.shape[0]]
def small(a,b,c):
    den=a+b+c-2;r=(a*b*c+den-1)//den
    rng=np.random.default_rng(20261211+b)
    xyz=[(rng.integers(1,1000,a),rng.integers(1,1000,b),rng.integers(1,1000,c)) for _ in range(r)]
    check(('small',a,b,c,r),matrix(a,b,c,xyz))
H2=[[1,1,1],[2,3,3],[3,4,5],[4,6,7],[5,7,9],[6,9,11],[7,10,12],[8,12,14],[9,13,16],[10,15,18]]
H3=[[1,1,1],[2,3,4],[3,5,6],[2,4,4],[3,6,7],[7,14,17],[1,3,2],[2,5,5],[3,7,7]]
if __name__=='__main__':
    for a,p,q,n,profiles in [(3,10,15,18,H2),(4,3,6,8,H3)]:
        check(('cross',a,p,q,n),cross(a,p,q,n))
        for e,d,h in profiles:
            arithmetic(a,p,q,e,d,n,h)
            check(('D',a,p,q,e,d,n,h),diagonal(a,p,q,e,d,n,h))
    for b in range(5,11):small(3,b,3*b//2)
    for b in (4,7):small(4,b,2*b)
    print('ALL_58_RANK_CHECKS_AND_19_AFFINE_BUDGETS_PASSED')
