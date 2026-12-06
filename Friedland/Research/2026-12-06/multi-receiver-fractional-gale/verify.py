import numpy as np
from math import gcd

def ceil(a,b): return (a+b-1)//b

def rr(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p; piv=[]
    for j in range(A.shape[1]):
        k=len(piv); z=np.flatnonzero(A[k:,j])
        if not len(z): continue
        i=k+z[0]; A[[k,i]]=A[[i,k]]; A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        ix=np.flatnonzero(A[:,j]); ix=ix[ix!=k]
        A[ix]=(A[ix]-A[ix,j,None]*A[k])%p; piv.append(j)
        if len(piv)==A.shape[0]: break
    return A,piv

def ker(A,p):
    R,P=rr(A,p); n=R.shape[1]; F=[i for i in range(n) if i not in P]; B=np.zeros((n,len(F)),dtype=np.int64); B[F,np.arange(len(F))]=1
    B[P,:]=-R[:len(P),F]%p
    return B

def solve(A,b,p):
    R,P=rr(np.column_stack((A,b)),p); assert P==list(range(A.shape[0])) or len(P)==A.shape[0] and P[-1]<A.shape[1]
    z=np.zeros(A.shape[1],dtype=np.int64); z[P]=R[:len(P),-1]; assert np.array_equal(A@z%p,b%p); return z

def run(a,b,d,p):
    D=a+b-2+d; L,e=divmod(D,d); q,h=divmod(d-e,e); r=a*b-D; k=ceil(r*d,D); c=r-k
    assert e>=2 and e<=min(a-3,b-d-1) and (not h or e*h<=L) and L+1+(q+bool(h))*L<=b
    assert r==ceil(a*b*c,a+b+c-2) and b<=c<=(a-1)*(b-1)
    rng=np.random.default_rng(8421+a*100+b*10+d+p); x=rng.integers(0,p,(r,a)); y=rng.integers(0,p,(r,b)); H=ker(np.einsum('ia,ib->iab',x,y).reshape(r,a*b),p); assert H.shape==(a*b,D)
    HM=H.reshape(a,b,D); Ns=[]
    for i in range(r):
        N=ker(np.vstack((np.einsum('a,abd->bd',x[i],HM),np.einsum('b,abd->ad',y[i],HM))),p); assert N.shape==(D,d); Ns.append(N)
    f=max(0,r-k*L); w=ceil(f*h,e); assert (q+1)*f+w<=k
    sizes=[L+1]*f+[L]*(k-f) if f else [min(L,max(0,r-j*L)) for j in range(k)]; assert sum(sizes)==r
    groups=[]; at=0
    for sz in sizes: groups.append(list(range(at,at+sz))); at+=sz
    G=np.zeros((k,r),dtype=np.int64)
    for j,I in enumerate(groups): G[j,I]=1
    residual=[]; quot={}
    def W(j):
        if j not in quot:
            quot[j]=ker(np.hstack([Ns[i] for i in groups[j]]).T,p).T; assert quot[j].shape==(e,D)
        return quot[j]
    for j in range(f):
        I=groups[j]; M=np.hstack([Ns[i] for i in I]); U=ker(M,p); assert U.shape[1]==d-e
        A=[Ns[i]@U[z*d:(z+1)*d]%p for z,i in enumerate(I)]
        eq=[]
        for s in range(q):
            v=f+j*q+s; G[v,I[0]]=1; eq.append(W(v)@A[0]%p)
        R=ker(np.vstack(eq) if eq else np.zeros((0,d-e),dtype=np.int64),p); assert R.shape[1]==h
        residual.append([v@R%p for v in A])
    for z in range(w):
        v=f+f*q+z
        for j in range(f):
            target=np.zeros((e,h),dtype=np.int64)
            for t in range(h):
                pos=j*h+t
                if pos//e==z:target[pos%e,t]=1
            T=np.column_stack([(W(v)@A%p).reshape(-1) for A in residual[j]])
            assert len(rr(T,p)[1])==e*h
            G[v,groups[j]]=solve(T,target.reshape(-1),p)
    assert len(rr(G,p)[1])==k
    M=np.zeros((k*D,r*d),dtype=np.int64)
    for j in range(k):
        for i in np.flatnonzero(G[j]): M[j*D:(j+1)*D,i*d:(i+1)*d]=G[j,i]*Ns[i]%p
    rk=len(rr(M,p)[1]); assert rk==r*d
    print(f'p={p} format={(a,b,c)} r={r} D={D} d={d} L={L} e={e} q={q} h={h} f={f} shared={w} rank={rk}/{r*d}',flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for case in [(5,7,4),(5,11,3),(5,13,7),(6,11,4),(6,13,7),(6,24,5),(7,23,5)]:run(*case,p)
    count=0
    for D in range(3,150):
        for d in range(2,D):
            L,e=divmod(D,d)
            if not e:continue
            q,h=divmod(d-e,e)
            for r in (1,D-1,D,D+1,2*D+7):
                k=ceil(r*d,D); f=max(0,r-k*L); w=ceil(f*h,e)
                assert (q+1)*f+w<=k and f<=k
                count+=1
    print('arithmetic checks',count)
