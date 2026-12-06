import numpy as np
from scan import bounds,ceil

def rr(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p; piv=[]
    for j in range(A.shape[1]):
        k=len(piv); z=np.flatnonzero(A[k:,j])
        if not len(z):continue
        i=k+z[0]; A[[k,i]]=A[[i,k]]; A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        ix=np.flatnonzero(A[:,j]); ix=ix[ix!=k]
        A[ix]=(A[ix]-A[ix,j,None]*A[k])%p; piv.append(j)
        if len(piv)==A.shape[0]:break
    return A,piv

def ker(A,p):
    R,P=rr(A,p); n=R.shape[1]; F=[i for i in range(n) if i not in P]
    B=np.zeros((n,len(F)),dtype=np.int64); B[F,np.arange(len(F))]=1
    B[P,:]=-R[:len(P),F]%p
    return B

def run(a,b,d,c,p):
    D=a+b-2+d; L,e=divmod(D,d); q,h=divmod(d-e,e); r=a*b-D; k=r-c
    old,new,G,params=bounds(a,b,d,c); assert old>=G>new
    rng=np.random.default_rng(7612+a*100+b*10+d+p+c)
    x=rng.integers(0,p,(r,a)); y=rng.integers(0,p,(r,b))
    H=ker(np.einsum('ia,ib->iab',x,y).reshape(r,a*b),p); assert H.shape==(a*b,D)
    HM=H.reshape(a,b,D); Ns=[]
    for i in range(r):
        N=ker(np.vstack((np.einsum('a,abd->bd',x[i],HM),np.einsum('b,abd->ad',y[i],HM))),p)
        assert N.shape==(D,d); Ns.append(N)
    f=r-k*L; w=k-f*(q+1); assert f>0 and w*e>=f*h
    sizes=[L+1]*f+[L]*(k-f); assert sum(sizes)==r
    groups=[]; at=0
    for sz in sizes:groups.append(list(range(at,at+sz)));at+=sz
    Gmat=np.zeros((k,r),dtype=np.int64)
    for j,I in enumerate(groups):Gmat[j,I]=1
    residual=[]; quot={}
    for j in range(f,k):
        quot[j]=ker(np.hstack([Ns[i] for i in groups[j]]).T,p).T
        assert quot[j].shape==(e,D)
    for j in range(f):
        I=groups[j]; U=ker(np.hstack([Ns[i] for i in I]),p); assert U.shape[1]==d-e
        A=[Ns[i]@U[z*d:(z+1)*d]%p for z,i in enumerate(I)]
        eq=[]
        for s in range(q):
            v=f+j*q+s; Gmat[v,I[0]]=1; eq.append(quot[v]@A[0]%p)
        R=ker(np.vstack(eq) if eq else np.zeros((0,d-e),dtype=np.int64),p);assert R.shape[1]==h
        residual.append([v@R%p for v in A])
    J=np.zeros((w*e,f*h),dtype=np.int64)
    for z in range(w):
        v=f+f*q+z
        for j in range(f):
            alpha=rng.integers(0,p,L+1);Gmat[v,groups[j]]=alpha
            J[z*e:(z+1)*e,j*h:(j+1)*h]=quot[v]@sum(co*A for co,A in zip(alpha,residual[j]))%p
    rank=len(rr(J,p)[1]);assert f*h-rank<=new
    assert len(rr(Gmat,p)[1])==k
    literal='not run'
    if r*d<=900:
        M=np.zeros((k*D,r*d),dtype=np.int64)
        for j in range(k):
            for i in np.flatnonzero(Gmat[j]):M[j*D:(j+1)*D,i*d:(i+1)*d]=Gmat[j,i]*Ns[i]%p
        rk=len(rr(M,p)[1]);assert r*d-rk==f*h-rank;literal=f'{rk}/{r*d}'
    print(f'p={p} format={(a,b,c)} r={r} d={d} L={L} e={e} h={h} old={old} cap={new} G={G} Jrank={rank}/{f*h} literal={literal}',flush=True)

if __name__=='__main__':
    for p in (1009,1013):
        for case in [(5,11,5,25),(5,13,6,31),(5,15,7,36),(5,19,9,44),(5,20,9,48),(8,35,15,163),(9,40,13,235)]:run(*case,p)
