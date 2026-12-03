"""Exact checks of cyclic block theorem and literal Jacobians."""
import numpy as np
import sympy as sp
from explore import rank
from fourier import incidence,kernel
from numba import njit
@njit
def rank_mod(A,p):
    A=A.copy(); m,n=A.shape; k=0
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        if i!=k:
            for l in range(j,n):A[i,l],A[k,l]=A[k,l],A[i,l]
        e=p-2;v=A[k,j];iv=1
        while e:
            if e%2:iv=iv*v%p
            v=v*v%p;e//=2
        for l in range(j,n):A[k,l]=A[k,l]*iv%p
        for i in range(k+1,m):
            v=A[i,j]
            if v:
                for l in range(j,n):A[i,l]=(A[i,l]-v*A[k,l])%p
        k+=1
        if k==m:break
    return k

def params(h,b):
    r=h*b
    return list(range(2*h)),[h*j for j in range(b)],[h*v for v in range(b)]+[h*v+g for g in range(1,h) for v in (0,1)],r

def block_checks(h,b,p):
    A,B,C,r=params(h,b); M,I=incidence(A,B,C,r); a=len(A); c=len(C); d=a+b+c
    assert a*b*c==r*(d-2)
    K=[kernel(m,p) for m in M]; eta=np.arange(b,dtype=np.int64)**2
    for t in range(r):
        k=K[t]; assert k.shape==(2*c,h-1)
        u=(t+1)%r; L=np.zeros((h,d),dtype=np.int64)
        for g in range(h):
            L[g,g]=L[g,g+h]=1
            for j,z in enumerate(C):
                if z%h==(u-g)%h:L[g,a+b+j]=-1
        assert not np.any((L@M[u])%p)
        P=np.zeros_like(M[t]);edges=I[t];w=eta[edges[:,1]-a]%p
        for j,(i,jj,k0) in enumerate(edges):P[i,j]=P[k0,j]=w[j]
        assert rank(L@P@k%p,p)==h-1
    return r

def literal_jacobian(A,B,C,r,p,eps=1):
    g=int(sp.primitive_root(p));root=pow(g,(p-1)//r,p);assert pow(root,r,p)==1 and all(pow(root,r//q,p)!=1 for q in sp.factorint(r))
    a,b,c=map(len,(A,B,C));d=a+b+c;J=np.zeros((a*b*c,r*d),dtype=np.int64)
    for l in range(r):
        x,y,z=[np.array([pow(root,l*int(t),p) for t in ex],dtype=np.int64) for ex in (A,B,C)]
        y=y*(1+eps*np.arange(b,dtype=np.int64)**2*pow(root,l,p))%p;off=l*d
        J[:,off:off+a]=np.einsum('il,j,k->ijkl',np.eye(a,dtype=np.int64),y,z).reshape(-1,a)%p
        J[:,off+a:off+a+b]=np.einsum('i,jl,k->ijkl',x,np.eye(b,dtype=np.int64),z).reshape(-1,b)%p
        J[:,off+a+b:off+d]=np.einsum('i,j,kl->ijkl',x,y,np.eye(c,dtype=np.int64)).reshape(-1,c)%p
    return J

def prime_for(r,start=1000):
    k=max(1,(start-1)//r)
    while not sp.isprime(k*r+1):k+=1
    return k*r+1

if __name__=='__main__':
    total=count=0
    for h in range(2,9):
        for b in sorted(set([2,3,2*h,2*h+1,2*h+5])):
            for p in (1009,1013):
                total+=block_checks(h,b,p);count+=1
    print(f'BLOCK_THEOREM {count} format/prime pairs; {total} blocks checked; all projected maps injective',flush=True)
    for h,b,start in [(2,4,1000),(2,5,1000),(3,6,1000),(3,7,1000),(4,8,1000),(3,6,2000)]:
        A,B,C,r=params(h,b);n=len(A)*len(B)*len(C);p=prime_for(r,start)
        for eps in range(1,9):
            result=rank_mod(literal_jacobian(A,B,C,r,p,eps),p)
            if result==n:break
        assert result==n
        print(f'LITERAL {len(A)}x{len(B)}x{len(C)} r={r} p={p} eps={eps} rank={result}/{n}',flush=True)
