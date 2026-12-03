"""Exact linear-pencil persistence; Toeplitz and literal checks. Offline."""
import numpy as np
from math import gcd
from collections import Counter
from sympy import primitive_root, isprime
from numba import njit
@njit(cache=True)
def elim(A,p,inv,full=True):
    A=A.copy()%p;h=0;P=np.empty(min(A.shape),np.int64)
    for j in range(A.shape[1]):
        if h==A.shape[0]:break
        z=h
        while z<A.shape[0] and A[z,j]==0:z+=1
        if z==A.shape[0]:continue
        for k in range(A.shape[1]):A[h,k],A[z,k]=A[z,k],A[h,k]
        v=inv[A[h,j]]
        for k in range(j,A.shape[1]):A[h,k]=A[h,k]*v%p
        for i in range(0 if full else h+1,A.shape[0]):
            if i==h:continue
            v=A[i,j]
            if v:
                for k in range(j,A.shape[1]):A[i,k]=(A[i,k]-v*A[h,k])%p
        P[h]=j;h+=1
    return A,P[:h]
INV={}
def rr(A,p,full=True):
    if p not in INV:INV[p]=np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
    return elim(np.asarray(A,dtype=np.int64),p,INV[p],full)
def rank(A,p):return len(rr(A,p,False)[1])
def rowbasis(A,p):
    R,I=rr(A,p);return R[:len(I)]
def null(A,p):
    A=np.asarray(A,dtype=np.int64);R,I=rr(A,p);J=np.setdiff1d(np.arange(A.shape[1]),I)
    N=np.zeros((A.shape[1],len(J)),np.int64);N[J,np.arange(len(J))]=1;N[I,:]=-R[:len(I),J]%p
    assert not np.any(A@N%p);return N

def canonical(A,B,p):
    # Constant invertible operations reduce A to diag(I_k,0).
    m,n=A.shape;_,I=rr(A,p);k=len(I);J=np.setdiff1d(np.arange(n),I)
    if not k:return 0,np.zeros((0,0),np.int64),np.zeros((0,n),np.int64),np.zeros((m,0),np.int64),B.copy()%p
    _,P=rr(A[:,I].T,p);Q=np.setdiff1d(np.arange(m),P)
    M=A[np.ix_(P,I)];Id=np.eye(k,dtype=np.int64);Ri,Pi=rr(np.hstack([M,Id]),p)
    assert np.array_equal(Pi,np.arange(k));Mi=Ri[:,k:];assert np.array_equal(M@Mi%p,Id)
    K=Mi@A[np.ix_(P,J)]%p;V=A[np.ix_(Q,I)]
    Bt=Mi@B[np.ix_(P,I)]%p;C=(Mi@B[np.ix_(P,J)]-Bt@K)%p
    D=(B[np.ix_(Q,I)]-V@Bt)%p;E=(B[np.ix_(Q,J)]-B[np.ix_(Q,I)]@K-V@C)%p
    assert not np.any((A[np.ix_(Q,J)]-V@K)%p)
    return k,Bt,C,D,E

def chain(A,B,p):
    k,P,Q,R,S=canonical(A,B,p);n=A.shape[1];d=n-k
    H=np.zeros((0,k),np.int64);leading=[d];dims=[k];stop='zero'
    if d:
        for step in range(k+1):
            right=np.vstack([S,H@Q%p]);left=np.vstack([R,H@P%p]);leading.append(d-rank(right,p))
            Hnext=rowbasis(null(right.T,p).T@left%p,p)
            assert rank(np.vstack([H,Hnext]),p)==Hnext.shape[0]
            dims.append(k-Hnext.shape[0])
            if not leading[-1]:break
            if Hnext.shape[0]==H.shape[0]:stop='stable';break
            H=Hnext
        else:raise AssertionError('chain failed to stabilize')
    defect=leading[-1];budget=sum(x-defect for x in leading)
    assert len(leading)<=k+2 and all(x>=y for x,y in zip(leading,leading[1:]))
    assert budget<=rank(B,p),(budget,rank(B,p),leading)
    return dict(rank0=k,generic_rank=n-defect,leading=leading,images=dims,budget=budget,perturb_rank=rank(B,p),stop=stop)

def toeplitz(coefs,k,p):
    m,n=coefs[0].shape;M=np.zeros((k*m,k*n),np.int64)
    for i in range(k):
        for j in range(i+1):
            if i-j<len(coefs):M[i*m:(i+1)*m,j*n:(j+1)*n]=coefs[i-j]
    return k*n-rank(M,p)
def full_poly_rank(coefs,p):
    m,n=coefs[0].shape;bound=(len(coefs)-1)*min(m,n);assert p>bound;best=0
    for t in range(bound+1):
        A=sum(pow(t,j,p)*M for j,M in enumerate(coefs))%p;best=max(best,rank(A,p))
        if best==min(m,n):break
    return best

def compact(L):return [(x,L.count(x)) for x in sorted(set(L),reverse=True)]
def check_small():
    count=checks=0
    for p in (101,103):
        rng=np.random.default_rng(81273+p)
        cases=[]
        for m,n in [(2,2),(3,5),(5,3),(6,6),(8,7),(7,8)]:
            for i in range(5):
                k=i%min(m,n);A=rng.integers(0,p,(m,k))@rng.integers(0,p,(k,n))%p
                B=rng.integers(0,p,(m,n)) if i%2 else rng.integers(0,p,(m,k))@rng.integers(0,p,(k,n))%p
                cases.append((A,B))
        for n in (2,3,6,10):
            A=np.diag(np.ones(n-1,dtype=np.int64),1);B=np.eye(n,dtype=np.int64)
            I=chain(A,B,p);assert I['leading']==[1]*n+[0] and I['budget']==n
            cases.append((A,B))
        for A,B in cases:
            I=chain(A,B,p);assert I['generic_rank']==full_poly_rank([A,B],p);last=0
            for j in range(1,len(I['leading'])+1):
                z=toeplitz([A,B],j,p);assert z-last==I['leading'][j-1];last=z;checks+=1
            count+=1
    print('ABSTRACT',dict(pencils=count,toeplitz_checks=checks),flush=True)

def expected(a,b,c):return (a*b*c+a+b+c-3)//(a+b+c-2)
def actual_normals(a,b,r,p,rng):
    D=a*b-r;s=a+b-2
    for trial in range(1,10):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        V=null(np.einsum('ri,rj->rij',X,Y).reshape(r,-1),p)
        if V.shape[1]!=D:continue
        U=[]
        for x,y in zip(X,Y):
            M=np.vstack([np.kron(np.eye(a,dtype=np.int64),y[None,:]),np.kron(x[None,:],np.eye(b,dtype=np.int64))])@V%p
            U.append(rowbasis(M,p))
        if all(M.shape[0]==s for M in U):return X,Y,V,U,trial
    raise AssertionError('generic pair witness not found')
def reduced(U,Z,p):return np.vstack([np.hstack([int(z)*M%p for z in row]) for M,row in zip(U,Z)])
def check_boundary():
    for p in (1009,1013):
        for a,b in ((4,4),(4,7),(4,10)):
            c=(a-1)*(b-1);r=expected(a,b,c);assert r==c+1;D=a*b-r;assert D==a+b-2
            rng=np.random.default_rng(741+a*101+b*100+p);X,Y,V,U,tr=actual_normals(a,b,r,p,rng)
            Z=np.array([[pow(i,j,p) for j in range(c)] for i in range(1,r+1)],np.int64);assert rank(Z,p)==c
            N=np.diag(np.ones(c-1,dtype=np.int64),1);Z0=Z@N%p;assert np.all(np.any(Z0!=0,axis=1))
            A=reduced(U,Z0,p);B=reduced(U,Z,p);I=chain(A,B,p)
            assert I['generic_rank']==c*D and I['leading']==[D]*c+[0] and I['budget']==c*D==I['perturb_rank']
            assert rank((A+B)%p,p)==c*D
            C=reduced(U,rng.integers(0,p,(r,c),dtype=np.int64),p);G=chain(A,C,p)
            assert G['generic_rank']==c*D and G['leading'][1]==0
            print('BOUNDARY',dict(shape=(a,b,c),r=r,p=p,normal_dim=D,base_rank=r*c+I['rank0'],full_rank=a*b*c,leading_profile=compact(I['leading']),order=c,other_direction=compact(G['leading']),attempt=tr),flush=True)

def check_grouped():
    checks=0
    for p in (1009,1013):
        for a,b,c in ((3,3,3),(3,5,5),(4,4,4),(4,4,6),(5,8,9),(6,7,10),(7,8,9)):
            r=expected(a,b,c);rng=np.random.default_rng(4831+a*10000+b*100+c+p)
            X,Y,V,U,tr=actual_normals(a,b,r,p,rng);Z0=np.eye(c,dtype=np.int64)[np.arange(r)%c];Z1=rng.integers(0,p,(r,c),dtype=np.int64)
            A=reduced(U,Z0,p);B=reduced(U,Z1,p);I=chain(A,B,p)
            literal=rank((A+B)%p,p);assert literal<=I['generic_rank']
            last=0
            for k in range(1,min(3,len(I['leading']))+1):
                z=toeplitz([A,B],k,p);assert z-last==I['leading'][k-1];last=z;checks+=1
            if (a,b,c) in ((3,3,3),(3,5,5)):assert full_poly_rank([A,B],p)==I['generic_rank']
            else:assert I['generic_rank']==A.shape[1]
            print('GROUPED',dict(shape=(a,b,c),r=r,p=p,defect0=A.shape[1]-I['rank0'],defect_generic=A.shape[1]-I['generic_rank'],leading=compact(I['leading']),iterations=len(I['leading'])-1,literal_defect=A.shape[1]-literal),flush=True)
    print('GROUPED_SUMMARY',dict(pencils=14,toeplitz_checks=checks),flush=True)

def linearize(J0,J1,J2):
    m,n=J0.shape;I=np.eye(n,dtype=np.int64);Z=np.zeros((m,n),np.int64)
    return np.block([[J0,Z],[np.zeros((n,n),np.int64),I]]),np.block([[J1,J2],[-I,np.zeros((n,n),np.int64)]])
def original_coeffs(X,Y,Z,dX,dY,dZ,p):
    a,b,c=X.shape[1],Y.shape[1],Z.shape[1];E=[np.eye(k,dtype=np.int64) for k in (a,b,c)];J=[[],[],[]]
    for x,y,z,u,v,w in zip(X,Y,Z,dX,dY,dZ):
        for h in E[0]:
            J[0].append(np.einsum('i,j,k->ijk',h,y,z).ravel());J[1].append((np.einsum('i,j,k->ijk',h,v,z)+np.einsum('i,j,k->ijk',h,y,w)).ravel());J[2].append(np.einsum('i,j,k->ijk',h,v,w).ravel())
        for h in E[1]:
            J[0].append(np.einsum('i,j,k->ijk',x,h,z).ravel());J[1].append((np.einsum('i,j,k->ijk',u,h,z)+np.einsum('i,j,k->ijk',x,h,w)).ravel());J[2].append(np.einsum('i,j,k->ijk',u,h,w).ravel())
        for h in E[2]:
            J[0].append(np.einsum('i,j,k->ijk',x,y,h).ravel());J[1].append((np.einsum('i,j,k->ijk',u,y,h)+np.einsum('i,j,k->ijk',x,v,h)).ravel());J[2].append(np.einsum('i,j,k->ijk',u,v,h).ravel())
    return [np.array(M,dtype=np.int64)%p for M in J]
def weights(a,b,c,r):
    g=gcd(a,r);A=a//g;R=r//g;inv=pow(A,-1,R) if R>1 else 0;counts=Counter();G=[]
    for i in range(c):
        v=inv*(i*R//c)%R;G.append(v+R*counts[v]);counts[v]+=1
    assert len(set(G))==c and max(G)<r
    return [i*r//a for i in range(a)],list(range(b)),G
def check_quadratic():
    count=checks=0
    for a,b,c in ((4,4,4),(5,8,9),(6,7,10)):
        r=expected(a,b,c);pr=[];i=1
        while len(pr)<2:
            p=i*r+1;i+=1
            if p>=101 and isprime(p):pr.append(p)
        for p in pr:
            rng=np.random.default_rng(52291+p);zeta=pow(int(primitive_root(p)),(p-1)//r,p)
            X,Y,Z=[np.array([[pow(zeta,i*j%r,p) for j in W] for i in range(r)],np.int64) for W in weights(a,b,c,r)]
            dX,dY,dZ=[rng.integers(0,p,V.shape,dtype=np.int64) for V in (X,Y,Z)];J=original_coeffs(X,Y,Z,dX,dY,dZ,p);A,B=linearize(*J);I=chain(A,B,p);n=a*b*c
            assert I['generic_rank']==2*n;last=0
            for k in range(1,min(3,len(I['leading']))+1):
                z=toeplitz(J,k,p);assert z-last==I['leading'][k-1];last=z;checks+=1
            literal=[]
            for t in (1,2):
                F=[(U+t*dU)%p for U,dU in zip((X,Y,Z),(dX,dY,dZ))];M=original_coeffs(*F,*[np.zeros_like(U) for U in F],p)[0]
                assert np.array_equal(M,(J[0]+t*J[1]+t*t*J[2])%p);literal.append(rank(M,p))
            assert max(literal)==n
            print('QUADRATIC',dict(shape=(a,b,c),r=r,p=p,initial_defect=2*n-I['rank0'],leading=I['leading'],full=n,literal=literal),flush=True);count+=1
    print('QUADRATIC_SUMMARY',dict(pencils=count,toeplitz_checks=checks),flush=True)
if __name__=='__main__':
    import sys
    for mode in sys.argv[1:] or ['small','boundary','grouped','quadratic']:globals()['check_'+mode]()
