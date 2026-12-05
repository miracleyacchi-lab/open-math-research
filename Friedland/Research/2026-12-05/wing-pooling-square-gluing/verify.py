"""Exact literal coefficient matrices for wing pooling and mixed probes.
Python 3 + NumPy + Numba. No floating point. See PROOF.md.
"""
import numpy as np
from numba import njit
from math import isqrt
from random import Random

@njit
def rank(A,p):
    A=A.copy(); r=0; m,n=A.shape
    for j in range(n):
        i=r
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for z in range(j,n):A[r,z],A[i,z]=A[i,z],A[r,z]
        v=A[r,j]
        for i in range(r+1,m):
            u=A[i,j]
            if u:
                for z in range(j+1,n):A[i,z]=(v*A[i,z]-u*A[r,z])%p
                A[i,j]=0
        r+=1
        if r==m:break
    return r

@njit
def kernel(A,p,inv):
    A=A.copy(); m,n=A.shape;r=0;piv=np.empty(min(m,n),np.int64)
    for j in range(n):
        i=r
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for z in range(j,n):A[r,z],A[i,z]=A[i,z],A[r,z]
        v=inv[A[r,j]]
        for z in range(j,n):A[r,z]=A[r,z]*v%p
        for i in range(m):
            u=A[i,j]
            if i!=r and u:
                for z in range(j+1,n):A[i,z]=(A[i,z]-u*A[r,z])%p
                A[i,j]=0
        piv[r]=j;r+=1
        if r==m:break
    K=np.zeros((n,n-r),np.int64); h=0;v=0
    for j in range(n):
        if h<r and j==piv[h]:h+=1;continue
        K[j,v]=1
        for i in range(r):K[piv[i],v]=-A[i,j]%p
        v+=1
    return K

def prime(p):return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def setup(k,base):
    p=((base-1+k-1)//k)*k+1
    while not prime(p):p+=k
    z=next(pow(i,(p-1)//k,p) for i in range(2,p) if len({pow(pow(i,(p-1)//k,p),j,p) for j in range(k)})==k)
    return p,z,np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
def unit(n,i):
    x=np.zeros(n,np.int64);x[i]=1;return x

def cells(a,b,k,w,roots,p):
    out=[]
    for i in range(a):
        for j in range(b):
            if i==j and i<k:continue
            f=[1]
            for t in ([roots[i]] if i<k else [])+([roots[j]] if j<k else []):
                g=[0]*(len(f)+1)
                for l,x in enumerate(f):g[l]=(g[l]-t*x)%p;g[l+1]=(g[l+1]+x)%p
                f=g
            for h in range(w-len(f)+1):out.append((i,j,h,np.array(f,np.int64)))
    return out

def matrix(probes,cs,w,p):
    M=np.zeros((len(probes)*w,len(cs)),np.int64)
    for l,(x,y) in enumerate(probes):
        for c,(i,j,h,f) in enumerate(cs):M[l*w+h:l*w+h+len(f),c]=int(x[i])*int(y[j])*f%p
    return M

def square_probes(k,w,v,g,p,z,rng,mode):
    if mode=='fourier':
        Q=[]
        for l in range((v+bool(g)+k-2)//(k-1)):
            A=[rng.randrange(1,p) for _ in range(k)]
            for h in range(k-1):
                Q.append((np.array([A[i]*pow(z,h*i,p)%p for i in range(k)],np.int64),np.array([pow(z,-h*i,p) for i in range(k)],np.int64)))
        return Q[:v+bool(g)]
    return [(np.array([rng.randrange(1,p) for _ in range(k)],np.int64),np.array([rng.randrange(1,p) for _ in range(k)],np.int64)) for _ in range(v+bool(g))]

def trial(a,b,k,w,p,z,inv,rng,mode):
    roots=rng.sample(range(1,p),k); C=(a-k)*(b-k);J=a+b-2*k
    f,d=divmod(k*(w-1),w);u,e=divmod(J*d,w);Ds=k*(k-1)*(w-2);v,g=divmod(Ds,w)
    sp=square_probes(k,w,v,g,p,z,rng,mode);cs=cells(k,k,k,w,roots,p)
    S=matrix(sp,cs,w,p)
    if rank(S[:v*w],p)!=v*w or rank(S,p)!=Ds:return 'square-specialization',None
    if g:
        K=kernel(S[:v*w],p,inv)
        assert K.shape[1]==g and np.all(S[:v*w]@K%p==0)
        V=np.array([[pow(t,j,p) for j in range(w)] for t in roots[:w]],np.int64)
        M=V@(S[v*w:]@K%p)%p
        assert rank(M,p)==g
        # Select the complement of E to contain as many independent square rows as possible.
        inds=[]
        for i in range(w):
            if rank(M[inds+[i]],p)>len(inds):inds.append(i)
        assert len(inds)==g
        F=inds[:min(g,w-e)]
        F+= [i for i in range(w) if i not in F][:w-e-len(F)]
        E=[i for i in range(w) if i not in F]
        assert rank(M[F],p)==min(g,w-e)
    else:E=list(range(e))
    perm=E+[i for i in range(w) if i not in E]
    support=[{perm[(j*d+l)%w] for l in range(d)} for j in range(J)]
    counts=[sum(i in s for s in support) for i in range(w)]
    assert counts==[u+int(i in E) for i in range(w)]
    groups=[];init=[]
    lines=[(0,i) for i in range(k,a)]+[(1,j) for j in range(k,b)]
    for (side,i),sup in zip(lines,support):
        G0=[h for h in range(w) if h not in sup]
        rem=[h for h in range(k) if h not in G0]
        G=[G0]+[rem[t:t+w] for t in range(0,len(rem),w)]
        assert all(len(X)==w for X in G[1:]) and sum(len(X)-1 for X in G)==f
        groups.append(G0)
        for X in G:
            for h in X[1:]:
                if side==0:init.append((unit(a,i),(unit(b,h)-unit(b,X[0]))%p))
                else:init.append(((unit(a,h)-unit(a,X[0]))%p,unit(b,i)))
    def pad(x,y):return np.pad(x,(0,a-k)),np.pad(y,(0,b-k))
    def pooled(h,eps,marked=None):
        if marked is None:x,y=pad(np.ones(k,np.int64),np.ones(k,np.int64))
        else:x,y=pad(*marked)
        for j,((side,i),G0) in enumerate(zip(lines,groups)):
            s=int(sum(y[G0]) if side==0 else sum(x[G0]))%p
            if not s:return None
            value=pow(j+1,h,p)*pow(s,-1,p)*pow(eps,-1,p)%p
            if side==0:x[i]=value
            else:y[i]=value
        return x,y
    P=[(unit(a,i),unit(b,j)) for i in range(k,a) for j in range(k,b)]+init+[pad(*xy) for xy in sp[:v]]
    P += [pooled(h,3) for h in range(u)]
    if g+e:
        P.append(pooled(u,1,sp[v]) if g and e else pad(*sp[v]) if g else pooled(u,3))
    if g+e>w:P.append(pooled(u,3))
    if any(x is None for x in P):return 'marked-subset-sum',None
    D=w*C+J*k*(w-1)+Ds;full=C+J*f+v+u;assert D==w*full+g+e
    A=matrix(P,cells(a,b,k,w,roots,p),w,p)
    assert A.shape[1]==D
    qf=D//w; qc=(D+w-1)//w
    assert len(P)==qc
    rf=rank(A[:qf*w],p); rc=rank(A,p)
    if rf!=qf*w or rc!=D:return 'nonzero-epsilon-specialization',(rf,rc,qf*w,D)
    assert rank(A.T.copy(),p)==D
    return 'pass',(D,qf,qc,g,e,full)

def audit():
    rng=Random(20261205); total=0; retry=0; mixes=0;over=0; modes={};counts={}
    cases=[(3,3,3,2),(4,5,3,2),(5,8,3,3),(4,4,4,3),(5,7,4,3),(7,9,4,3),(5,6,5,3),(5,7,5,4),(7,8,5,4),(7,10,5,4),(6,8,6,4),(7,9,6,5),(8,10,6,5),(7,7,7,6),(8,9,7,6),(10,11,7,6),(8,9,8,5),(9,11,8,7),(10,12,9,7),(7,11,5,3),(10,14,5,4)]
    for a,b,k,w in cases:
        for base in [10000,20000]:
            p,z,inv=setup(k,base)
            for mode in ['random','fourier']:
                if mode=='fourier' and (k,w)==(4,3):continue
                for attempt in range(4):
                    status,data=trial(a,b,k,w,p,z,inv,rng,mode)
                    if status=='pass':break
                    retry+=1;print('RETRY',a,b,k,w,p,mode,status,data,flush=True)
                assert status=='pass',(a,b,k,w,p,mode,status,data)
                D,qf,qc,g,e,full=data;total+=1;mixes+=bool(g and e);over+=g+e>w;modes[mode]=modes.get(mode,0)+1
                print('PASS',a,b,k,w,p,mode,'D',D,'floor/ceil',qf,qc,'remainders',g,e,flush=True)
    print('TOTAL',total,'mixed',mixes,'overfull',over,'retries',retry,'modes',modes,flush=True)
    # Separate combinatorial verification: arbitrary J,k,w, even/odd and degenerate cases.
    n=0
    for k in range(2,51):
        for w in range(2,k+1):
            f,d=divmod(k*(w-1),w)
            for J in range(31):
                u,e=divmod(J*d,w);counts=[0]*w
                for j in range(J):
                    S={(j*d+l)%w for l in range(d)};assert len(S)==d
                    for i in S:counts[i]+=1
                assert counts==[u+int(i<e) for i in range(w)]
                for q in [0,u,max(0,u-1),u+1]:assert sum(min(q,x) for x in counts)==min(q*w,J*d)
                n+=1
    print('ARITHMETIC',n,'PASS',flush=True)
if __name__=='__main__':audit()
