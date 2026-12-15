"""Compact independent finite-field replay; not a dependency of the paper proofs."""
import numpy as np
P=1000003
rng=np.random.default_rng(20261215)
def rref(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    r=0; piv=[]
    for j in range(A.shape[1]):
        if r==len(A):break
        ii=np.flatnonzero(A[r:,j])
        if not len(ii):continue
        i=r+ii[0];A[[r,i]]=A[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
        f=A[:,j].copy();f[r]=0;A=(A-f[:,None]*A[r])%P
        piv.append(j);r+=1
    return A,piv
def rank(A):return len(rref(A)[1])
def null(A):
    R,piv=rref(A);free=[j for j in range(R.shape[1]) if j not in piv]
    B=np.zeros((len(free),R.shape[1]),dtype=np.int64)
    for i,j in enumerate(free):B[i,j]=1;B[i,piv]=-R[:len(piv),j]%P
    return B
def normals(X,Z,ids,p):
    n,a=X.shape;b=Z.shape[1];E=a*b-n
    U=null(np.einsum('ni,nj->nij',X,Z).reshape(n,a*b));assert len(U)==E
    F=U.reshape(E,a,b);V=[]
    for i in ids:
        C=np.concatenate([np.einsum('i,kij->jk',X[i],F),np.einsum('j,kij->ik',Z[i],F)],axis=0)%P
        B=null(C);assert len(B)==p
        V.append(B)
    return V
def grid(a,b,p,K,paired=False):
    l,m=a-1,b-1;M=b-p;u=(K+p)//(p+1);v=K-u;t=2 if paired else 1
    na=M-p*u-int(paired);cols=list(range(u))+list(range(na,na+v))
    assert u<=v<=p*u and v>=a-1 and na>=u+int(paired)
    alpha=rng.integers(1,P,(l,m));gamma=rng.integers(1,P,(m,p-1));beta=rng.integers(1,P,m)
    X=[];Z=[];J1=[];J2=[];rec=None
    for i in range(l):
        for j in range(m):
            if i==t and j>=M:continue
            x=np.zeros(a,dtype=np.int64);z=np.zeros(b,dtype=np.int64)
            x[i]=1;x[-1]=alpha[i,j];z[j]=1
            z[-1]=0 if i==0 else (beta[j] if i==t else i+2)
            if i==t:z[M:m]=gamma[j]
            if (i==0 or paired and i==1) and na<=j<M:x[t]=1
            if i==0 and j in cols:J1.append(len(X))
            if paired and i==1 and j in cols:J2.append(len(X))
            if paired and i==1 and j==u:rec=len(X)
            X.append(x);Z.append(z)
    ids=J1+J2+([rec] if paired else [])
    return normals(np.array(X),np.array(Z),ids,p)
for a,b,p in [(4,14,2),(5,18,2),(7,23,2),(8,32,2),(4,25,3),(5,30,3),(6,45,4),(4,43,5),(7,58,5),(4,55,6),(5,72,7)]:
    E=a+b-2+p
    for K in sorted({E//p,(E+p-1)//p}):
        u=(K+p)//(p+1);v=K-u
        if not (2<=K<=b-p and u<=v<=p*u and v>=a-1 and b-p>=(p+1)*u):continue
        assert rank(np.concatenate(grid(a,b,p,K)))==min(p*K,E)
        print('conormal',a,b,p,K,min(p*K,E),flush=True)
for a,b in [(4,17),(4,25),(5,18),(6,27),(7,24),(8,33)]:
    k=(a+b-1)//2;V=grid(a,b,2,k,True)
    q1=null(np.concatenate(V[:k]));q2=null(np.concatenate(V[k:2*k]))
    assert len(q1)==len(q2)==1 and rank(np.concatenate([q1,q2])@V[-1].T)==2
    print('paired',a,b,'2/2',flush=True)
for a,b,c in [(4,25,66),(5,18,61)]:
    E=a+b;L=E-2;n=a*b-E;D=n-c;S=2*c-n;g=(L-2)//2;extra=S-D*g
    assert 0<extra<=D//2 and (a*b*c+L+c-1)//(L+c)==n
    V=normals(rng.integers(1,P,(n,a)),rng.integers(1,P,(n,b)),range(n),2)
    residual=[];recovered=0
    for j in range(D):
        donors=V[2*j:2*j+2];Q=null(np.concatenate(donors));assert len(Q)==L-2
        private=V[2*D+j*g:2*D+(j+1)*g]
        assert rank(np.concatenate(private)@Q.T)==2*g
        recovered+=2*g
        r=null(np.concatenate(donors+private));assert len(r)==1;residual.append(r[0])
    for j in range(extra):
        target=V[2*D+D*g+j]
        assert rank(np.array(residual[2*j:2*j+2])@target.T)==2;recovered+=2
    actual=D*E+S*L+recovered;assert actual==E*c
    print('actual quotient block rank',a,b,c,actual,flush=True)
