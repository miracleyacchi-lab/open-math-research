"""Exact finite-field checks of literal Fourier-probe construction, not proof by sampling."""
import numpy as np
from numba import njit
from sympy import primitive_root
from math import ceil

@njit
def rank(A,p):
    A=A.copy()%p
    n,m=A.shape
    j=0
    for c in range(m):
        if j==n: break
        i=j
        while i<n and A[i,c]==0:i+=1
        if i==n:continue
        if i!=j:
            tmp=A[i].copy();A[i]=A[j];A[j]=tmp
        # fraction-free modular elimination; nonzero scaling preserves rank
        for i in range(j+1,n):
            z=A[i,c]
            if z!=0:
                for l in range(c,m):A[i,l]=(A[j,c]*A[i,l]-z*A[j,l])%p
        j+=1
    return j

def powers_polynomial(w,roots,p):
    base=np.array([1],dtype=np.int64)
    for u in roots:base=np.convolve(base,[-int(u),1])%p
    B=np.zeros((w,max(0,w-len(roots))),dtype=np.int64)
    for j in range(B.shape[1]):B[j:j+len(base),j]=base
    return B

def make_cols(a,b,k,w,u,p):
    out=[]
    for i in range(a):
        for j in range(b):
            if i==j and i<k:continue
            roots=([u[i]] if i<k else [])+([u[j]] if j<k else [])
            for coeff in powers_polynomial(w,roots,p).T:out.append((i,j,coeff.copy()))
    return out

def matrix(probes,cols,w,p):
    A=np.zeros((len(probes)*w,len(cols)),dtype=np.int64)
    if len(probes)==0:return A
    X=np.array([x for x,y in probes]);Y=np.array([y for x,y in probes]);
    for j,(i,k,coef) in enumerate(cols):A[:,j]=((X[:,i]*Y[:,k])[:,None]*coef[None,:]%p).ravel()
    return A

def block_probes(a,b,I,J,n,rng,p,fourier=False):
    w=len(I)
    if fourier:
        assert w==len(J) and (p-1)%w==0
        root=pow(int(primitive_root(p)),(p-1)//w,p)
        F=np.array([[pow(root,i*j,p) for i in range(w)] for j in range(w)],dtype=np.int64)
        assert rank(F,p)==w
        for _ in range(n):
            amp=rng.integers(1,p,size=w)
            for l in range(w):
                x=np.zeros(a,dtype=np.int64); y=np.zeros(b,dtype=np.int64)
                x[I]=amp*F[l]%p; y[J]=F[l];yield x,y
    else:
        for _ in range(n):
            x=np.zeros(a,dtype=np.int64); y=np.zeros(b,dtype=np.int64)
            x[I]=rng.integers(1,p,size=len(I));y[J]=rng.integers(1,p,size=len(J));yield x,y

def build(a,b,k,w,p,rng,u):
    groups=[list(range(j,j+w)) for j in range(0,k,w)]
    probes=[]; blocks=[]
    def add(I,J,ps):
        ps=list(ps);probes.extend(ps);blocks.append((I,J,ps))
    for i in range(k,a):
        for j in range(k,b):
            x=np.eye(a,dtype=np.int64)[i];y=np.eye(b,dtype=np.int64)[j];add([i],[j],[(x,y)])
    for I in groups:
        for j in range(k,b):add(I,[j],block_probes(a,b,I,[j],w-1,rng,p))
        for i in range(k,a):add([i],I,block_probes(a,b,[i],I,w-1,rng,p))
    for I in groups:
        for J in groups:
            add(I,J,block_probes(a,b,I,J,(w-1)*(w-2) if I==J else w-2,rng,p,I!=J))
    cols=make_cols(a,b,k,w,u,p)
    assert w*len(probes)==len(cols)==w*(a*b-k)-k*(a+b-2)
    for I,J,ps in blocks:
        cs=[c for c in cols if c[0] in I and c[1] in J]
        M=matrix(ps,cs,w,p)
        assert M.shape[0]==M.shape[1]
        if rank(M,p)!=len(cs):return None
    return cols,probes,blocks

def literal(a,b,k,w,u,probes,p):
    # actual coefficient matrix, selected marked pairs are coordinate pairs
    E=np.eye(a*b,dtype=np.int64)
    rows=[]
    for i in range(k):
        for d in range(w):
            row=np.zeros(w*a*b,dtype=np.int64);row[d*a*b+i*b+i]=1;rows.append(row)
        z=np.array([pow(int(u[i]),d,p) for d in range(w)],dtype=np.int64)
        for j in range(b):
            if j!=i:rows.append(np.kron(z,E[i*b+j]))
        for j in range(a):
            if j!=i:rows.append(np.kron(z,E[j*b+i]))
    for x,y in probes:
        xy=np.outer(x,y).ravel()%p
        for d in range(w):
            row=np.zeros(w*a*b,dtype=np.int64);row[d*a*b:(d+1)*a*b]=xy;rows.append(row)
    return np.array(rows)

def scalar_mixture_tests(p,rng):
    tests=0;retries=0
    for w in range(2,11):
        for n in range(1,11):
            for m in range(n+1):
                if w==2 or m==0:continue
                roots=rng.choice(np.arange(1,p),size=2*n,replace=False)
                B=[powers_polynomial(w,roots[2*i:2*i+2],p) for i in range(n)]
                target=min(m*w,n*(w-2))
                for retry in range(8):
                    W=rng.integers(0,p,size=(m,n)); A=np.concatenate([np.kron(W[:,i:i+1],B[i])%p for i in range(n)],axis=1)
                    if rank(A,p)==target and rank(A.T,p)==target:break
                else:raise AssertionError((p,w,n,m,target))
                retries+=retry;tests+=1
    print('scalar two-root mixtures',p,tests,'retries',retries,flush=True)
    return tests,retries

if __name__=='__main__':
    total=prefixes=literal_n=retry_n=scalar_n=scalar_retry=0
    for p in (2521,7561):
        rng=np.random.default_rng(20261205+p)
        z,t=scalar_mixture_tests(p,rng);scalar_n+=z;scalar_retry+=t
        for w in range(2,11):
            for k in (w,2*w):
                for a,b in ((k,k),(k+1,k+2)):
                    for retry in range(16):
                        u=rng.choice(np.arange(1,p),size=k,replace=False)
                        obj=build(a,b,k,w,p,rng,u)
                        if obj is not None:break
                    else:raise AssertionError(('build failed',p,w,k,a,b))
                    retry_n+=retry;cols,probes,blocks=obj
                    # Block-diagonal certificate; each block square invertible.
                    # All prefixes independent by row independence. Direct checks on smaller sizes.
                    D=len(cols);prefixes+=len(probes);total+=1
                    if w<=5:
                        A=matrix(probes,cols,w,p)
                        assert rank(A,p)==D and rank(A.T,p)==D
                        for h in sorted(set((0,len(probes)//2,len(probes)))):
                            B=literal(a,b,k,w,u,probes[:h],p)
                            expected=w*(a*b-k)-D+w*k+w*h # selected row/col + all scalar selected + background
                            assert expected==w*a*b-D+w*h
                            assert rank(B,p)==expected
                            literal_n+=1
                    print('local',p,'w,k,a,b',w,k,a,b,'rank',D,'blocks',len(blocks),'retry',retry,flush=True)
    print('TOTAL',total,'prefixes certified',prefixes,'literal direct',literal_n,'build retries',retry_n,'scalar cases',scalar_n,'scalar retries',scalar_retry,flush=True)
