"""Multi-mode Fourier family: exact finite-field verification."""
import numpy as np
from explore import rank
from fourier import incidence,kernel
from verify import rank_mod,prime_for
import sympy as sp

def params(h,b):
    assert h>=2 and b>=h+2 and (b+h)%2==0
    m=(b+h)//2;r=h*b
    if h%2==0:
        E=list(range(m)); O=list(range(b-m,b))
    else:
        E=list(range(0,b,2)); E+=(list(range(1,b,2))[:m-len(E)])
        rest=sorted(set(range(b))-set(E));O=rest+E[:m-len(rest)]
    assert len(set(E))==len(set(O))==m
    A=list(range(h))+[h,h+1];B=[h*j for j in range(b)];C=[h*v+g for g in range(h) for v in (E if g%2==0 else O)]
    assert len(set(A))==len(A) and len(set(B))==len(B) and len(set(C))==len(C)
    return A,B,C,r

def weights(h,b,p):
    eta=[]
    for s in range(1,h):
        u=np.array([pow(j,s,p) for j in range(b)],dtype=np.int64);delta=(b*u-u.sum())%p; e=np.cumsum(delta)%p; e=(e-e[0])%p
        assert np.array_equal((e-np.roll(e,1))%p,delta)
        eta.append(e)
    return np.array(eta)

def block_checks(h,b,p):
    A,B,C,r=params(h,b);M,I=incidence(A,B,C,r);a=len(A);c=len(C);d=a+b+c; assert a*b*c==r*(d-2)
    K=[kernel(m,p) for m in M];eta=weights(h,b,p); D=np.eye(h,dtype=np.int64)-np.roll(np.eye(h,dtype=np.int64),1,axis=0); V=D[:,[0]]-D[:,1:];assert rank(V,p)==h-1
    for t in range(r):
        k=K[t];assert k.shape==(d-2,h-1)
        scalars=[];edges=I[t]
        for s in range(1,h):
            u=(t+s)%r; L=np.zeros((h,d),dtype=np.int64)
            for j,x in enumerate(A):L[x%h,j]=1
            for j,z in enumerate(C):L[(u-z)%h,a+b+j]=-1
            assert not np.any((L@M[u])%p)
            # Compute actual shifted derivative (only A,C rows).
            P=np.zeros_like(M[t]);w=eta[s-1,edges[:,1]-a]
            for j,(i,jj,k0) in enumerate(edges):P[i,j]=P[k0,j]=w[j]
            Q=L@P@k%p
            v=V[:,s-1];i=int(np.flatnonzero(v)[0]);w0=Q[i]*pow(int(v[i]%p),-1,p)%p
            assert np.array_equal(Q,(v[:,None]*w0)%p)
            scalars.append(w0)
        assert rank(np.array(scalars),p)==h-1
    return r

def literal(h,b,p,eps=1):
    A,B,C,r=params(h,b);a=len(A);c=len(C);d=a+b+c;J=np.zeros((a*b*c,r*d),dtype=np.int64);g=int(sp.primitive_root(p));root=pow(g,(p-1)//r,p);assert pow(root,r,p)==1 and all(pow(root,r//q,p)!=1 for q in sp.factorint(r))
    eta=weights(h,b,p)
    for l in range(r):
        x,y,z=[np.array([pow(root,l*int(t),p) for t in ex],dtype=np.int64) for ex in (A,B,C)];v=np.array([pow(root,l*s,p) for s in range(1,h)],dtype=np.int64)
        y=y*(1+eps*(v@eta%p))%p;off=l*d
        J[:,off:off+a]=np.einsum('il,j,k->ijkl',np.eye(a,dtype=np.int64),y,z).reshape(-1,a)%p
        J[:,off+a:off+a+b]=np.einsum('i,jl,k->ijkl',x,np.eye(b,dtype=np.int64),z).reshape(-1,b)%p
        J[:,off+a+b:off+d]=np.einsum('i,j,kl->ijkl',x,y,np.eye(c,dtype=np.int64)).reshape(-1,c)%p
    return J

if __name__=='__main__':
    total=count=0
    for h in range(2,8):
        for b in (h+2,h+4,h+8):
            for p in (1009,1013):
                total+=block_checks(h,b,p);count+=1
    print(f'MULTI_BLOCK {count} format/prime pairs, {total} source blocks; all projected derivative maps jointly injective',flush=True)
    for h,b,start in [(2,4,1000),(3,5,1000),(3,7,1000),(4,6,1000),(5,7,1000),(3,5,2000)]:
        A,B,C,r=params(h,b);n=len(A)*len(B)*len(C);p=prime_for(r,start)
        for eps in range(1,9):
            R=rank_mod(literal(h,b,p,eps),p)
            if R==n:break
        assert R==n
        print(f'MULTI_LITERAL {len(A)}x{len(B)}x{len(C)} r={r} p={p} eps={eps} rank={R}/{n}',flush=True)
