"""Exact modular controls of multipole H2 and polynomial-pencil H3 proofs."""
import numpy as np
from numba import njit

@njit
def rref(M,p):
    A=M.copy()%p; m,n=A.shape; k=0; piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for l in range(n):A[i,l],A[k,l]=A[k,l],A[i,l]
        v=A[k,j];inv=1;e=p-2
        while e:
            if e%2:inv=inv*v%p
            v=v*v%p;e//=2
        for l in range(j,n):A[k,l]=A[k,l]*inv%p
        for i in range(m):
            if i!=k:
                v=A[i,j]
                if v:
                    for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
        piv[k]=j;k+=1
        if k==m:break
    return A,piv[:k]

def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    E,P=rref(M,p);n=M.shape[1];J=np.array([j for j in range(n) if j not in P],dtype=np.int64)
    N=np.zeros((n,len(J)),np.int64);N[J,np.arange(len(J))]=1;N[P,:]=-E[:len(P),J]%p
    assert not np.any(M@N%p);return N

def ceilrank(a,b,c):D=a+b+c-2;return (a*b*c+D-1)//D

def gate(b,c):
    r=ceilrank(3,b,c);p=r-b;q=r-c;u=2*b-r;v=2*c-r;h,t=divmod(p,u);H=h+bool(t)
    d=(u-t)*max(0,v-h*q)+t*max(0,v-(h+1)*q)
    return (H+2)*u<=r and d<=r,(r,p,q,u,v,h,t,H,d)

def multipole(b,c,prime):
    ok,(r,p,q,u,v,h,t,H,d)=gate(b,c);assert ok and r+H<prime
    rng=np.random.default_rng(20261210+10000*b+c);x=np.arange(1,r+1,dtype=np.int64)
    A=rng.integers(0,1009,(r,u),dtype=np.int64);Q=rng.integers(0,1009,(q,r),dtype=np.int64)
    poles=[np.array([pow(int(i+j+1),-1,prime) for i in x],dtype=np.int64) for j in range(H)]
    K0=np.concatenate([A,x[:,None]*A],axis=1)%prime
    K=np.concatenate([K0]+[f[:,None]*A%prime for f in poles],axis=1)
    _,I=rref(K.T,prime);assert len(I)==(H+2)*u
    M=K[I];E,_=rref(np.concatenate([M,np.eye(len(I),dtype=np.int64)],axis=1),prime)
    inv=E[:,len(I):];assert np.array_equal(M@inv%prime,np.eye(len(I),dtype=np.int64))
    L=np.zeros((p,(H+2)*u),dtype=np.int64)
    for j in range(h):L[j*u:(j+1)*u,(j+2)*u:(j+3)*u]=np.eye(u,dtype=np.int64)
    if t:L[h*u:,(h+2)*u:(h+2)*u+t]=np.eye(t,dtype=np.int64)
    P0=np.zeros((p,r),dtype=np.int64);P0[:,I]=L@inv%prime;assert np.array_equal(P0@K%prime,L)
    B=null(np.concatenate([Q,Q*x],axis=0),prime);assert B.shape==(r,v)
    RB=[Q@(f[:,None]*B%prime)%prime for f in poles]
    for k in range(1,H+1):assert rank(np.concatenate(RB[:k],axis=0),prime)==min(v,k*q)
    diag=np.einsum('ia,ib->iab',A,B).reshape(r,u*v)%prime
    def jet(P):
        S=np.zeros((p,q,u,v),dtype=np.int64)
        for f,R in zip(poles,RB):
            F=P@(f[:,None]*A%prime)%prime;S=(S+np.einsum('ia,jb->ijab',F,R))%prime
        return S.reshape(p*q,u*v)
    J=jet(P0);rank0=rank(J,prime);assert rank0==u*v-d
    assert rank(np.concatenate([diag,J],axis=0),prime)==u*v
    N=null(K0.T,prime);P1=rng.integers(0,1009,(p,N.shape[1]),dtype=np.int64)@N.T%prime
    P=(P0+P1)%prime
    pr=rank(np.concatenate([P,P*x],axis=0),prime);jr=rank(np.concatenate([diag,jet(P)],axis=0),prime)
    assert pr==2*p and jr==u*v
    print('H2',b,c,r,prime,'h/t',h,t,'residual',d,'special cross',rank0,'actual jet',jr,flush=True)

def degrees(r,b):
    k,t=divmod(r-b,b);return [k]*(b-t)+[k+1]*t

def pred(a,b,c,r):
    return sum(max(0,a-2-i-j) for i in degrees(r,b) for j in degrees(r,c))

def pencil_constraints(P,x,d):
    p,r=P.shape;M=np.zeros(((d+2)*p,(d+1)*r),np.int64)
    for k in range(d+2):
        if k:M[k*p:(k+1)*p,(k-1)*r:k*r]=P
        if k<=d:M[k*p:(k+1)*p,k*r:(k+1)*r]=-P*x
    return M

def curve(a,b,c,prime):
    r=ceilrank(a,b,c);d=a-3;x=np.arange(1,r+1,dtype=np.int64)
    rng=np.random.default_rng(20261210+10000*a+100*b+c)
    P=rng.integers(0,1009,(r-b,r),dtype=np.int64);Q=rng.integers(0,1009,(r-c,r),dtype=np.int64)
    for M,w in [(P,b),(Q,c)]:
        for h in range(d+1):assert (h+1)*r-rank(pencil_constraints(M,x,h),prime)==max(0,w*(h+1)-(r-w))
    # All coefficient constraints on the original G, without the diagonal.
    l=pencil_constraints(P,x,d);m=pencil_constraints(Q,x,d)
    left=np.kron(l,np.eye(r,dtype=np.int64));right=np.kron(m,np.eye(r,dtype=np.int64)).reshape(-1,d+1,r,r).transpose(0,1,3,2).reshape(-1,(d+1)*r*r)
    C=np.concatenate([left,right],axis=0);dim=C.shape[1]-rank(C,prime);assert dim==pred(a,b,c,r)
    diagonal=np.zeros(((d+1)*r,(d+1)*r*r),dtype=np.int64)
    for k in range(d+1):
        for i in range(r):diagonal[k*r+i,k*r*r+i*r+i]=1
    corank=C.shape[1]-rank(np.concatenate([C,diagonal],axis=0),prime)
    Y=null(P,prime);Z=null(Q,prime);X=np.array([[pow(int(t),j,prime) for j in range(a)] for t in x],np.int64)
    cols=[]
    for xx,y,z in zip(X,Y,Z):
        cols.extend(np.einsum('i,j,k->ijk',v,y,z).ravel() for v in np.eye(a,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',xx,v,z).ravel() for v in np.eye(b,dtype=np.int64))
        cols.extend(np.einsum('i,j,k->ijk',xx,y,v).ravel() for v in np.eye(c,dtype=np.int64))
    original=a*b*c-rank(np.stack(cols,axis=1),prime);assert original==corank
    print('curve',a,b,c,r,prime,'pred',dim,'conormal',corank,'lower',max(0,dim-(a-2)*r),flush=True)

if __name__=='__main__':
    import sys
    if 'curve' in sys.argv:
        for a,b,c in [(3,6,7),(4,4,5),(4,6,9),(5,5,6),(5,6,8),(6,6,7),(7,7,8)]:
            for p in (1009,1013):curve(a,b,c,p)
    else:
        cases=[(5,6),(6,7),(10,14),(14,20),(20,24),(39,64),(34,50),(87,144),(39,50)]
        for b,c in cases:
            if not gate(b,c)[0]:print('gate rejected',b,c,flush=True);continue
            for p in (1009,1013):multipole(b,c,p)
        n=0
        for k in range(1,81):
            for j in range(2,21):
                u=k*j if k>=2 else j+3
                if k==1:continue
                p=3*u*(u-1)//k-2*u;r=2*p+u;q=2*u-2-k;b=p+u;c=r-q
                assert 5<=b<c<2*(b-1) and r*(b+c+1)==3*b*c and gate(b,c)[0]
                n+=1
        print('perfect families arithmetic controls',n,flush=True)
