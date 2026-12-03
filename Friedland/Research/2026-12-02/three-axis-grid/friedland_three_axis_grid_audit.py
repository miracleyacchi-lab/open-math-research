"""Exact GF(p) audit of the constructive 3-axis one-point grid lemma.
Run: python friedland_three_axis_grid_audit.py
No floating point rank calculation. The paper proof is independent of this audit.
"""
import numpy as np
from numba import njit
from itertools import product
from math import prod

@njit
def rank_mod(M,p):
    A=M.copy()%p
    n,m=A.shape; k=0
    for j in range(m):
        if k==n: break
        i=k
        while i<n and A[i,j]==0: i+=1
        if i==n: continue
        if i!=k:
            for l in range(j,m): A[k,l],A[i,l]=A[i,l],A[k,l]
        x=int(A[k,j]); inv=1; base=x; e=p-2
        while e:
            if e%2: inv=inv*base%p
            base=base*base%p; e//=2
        for l in range(j,m): A[k,l]=A[k,l]*inv%p
        for i in range(k+1,n):
            z=A[i,j]
            if z:
                for l in range(j,m): A[i,l]=(A[i,l]-z*A[k,l])%p
        k+=1
    return k

def params(u,v,t,l):
    assert 2<=u and v>=u+1 and t>=1 and l>=0
    s=(u-1)*l; p0=t-l
    R=(v-1)*(t-s)-p0
    if s>t or R<0 or R%u: return None
    A=1+p0+R//u; B=1+s; C=(u-1)*(v-1)+1; w=t+1
    a,b,c=u*A,v*B,w*C;r=A*B*C;D=a+b+c-2
    assert D==u*v*w and a*b*c==r*D
    return A,B,C,w,p0,R

def groups(counts,u):
    d=list(counts); M=sum(d)//u
    assert sum(d)==u*M and max(d,default=0)<=M
    out=[]
    for rem in range(M,0,-1):
        assert max(d)<=rem
        g=sorted(range(len(d)),key=lambda i:(-d[i],i))[:u]
        assert all(d[i]>0 for i in g)
        for i in g:d[i]-=1
        out.append(g)
    assert not any(d)
    return out

def mat(u,v,w,center,arms):
    x,y,z=center; I=np.eye(u,dtype=np.int64);J=np.eye(v,dtype=np.int64);K=np.eye(w,dtype=np.int64)
    def f(y,z):return np.einsum('il,j,k->ijkl',I,y,z).reshape(u*v*w,u)
    def g(x,z):return np.einsum('i,jl,k->ijkl',x,J,z).reshape(u*v*w,v)
    def h(x,y):return np.einsum('i,j,kl->ijkl',x,y,K).reshape(u*v*w,w)
    return np.concatenate([f(y,z),g(x,z),h(x,y)]+[f(*a) for a in arms[0]]+[g(*a) for a in arms[1]]+[h(*a) for a in arms[2]],axis=1)

def explicit(u,v,t,l,p,seed):
    A,B,C,w,p0,R=params(u,v,t,l); s=B-1
    rng=np.random.default_rng(seed); I=np.eye(u,dtype=np.int64);J=np.eye(v,dtype=np.int64);K=np.eye(w,dtype=np.int64)
    first=[];second=[];third=[]
    counts=[0]*(v-1)
    for i in range(p0):
        j=i%(v-1); counts[j]+=1
        first.append((J[0]+J[j+1],K[i+1]))
    remain=[t-s-n for n in counts]
    assert min(remain)>=0
    for gg in groups(remain,u):
        y=J[[j+1 for j in gg]].sum(axis=0); z=np.r_[0,rng.integers(0,p,size=t,dtype=np.int64)]
        first.append((y,z))
    for _ in range(s):
        second.append((rng.integers(0,p,size=u,dtype=np.int64),np.r_[0,rng.integers(0,p,size=t,dtype=np.int64)]))
    for j in range(1,v):
        for k in range(1,u):third.append(((I[k]-pow(j,k,p)*I[0])%p,J[j]))
    assert (len(first),len(second),len(third))==(A-1,B-1,C-1)
    M=mat(u,v,w,(I[0],J[0],K[0]),(first,second,third))%p
    assert M.shape==(u*v*w,u*v*w+2)
    return rank_mod(M,p),M.shape

def grid(u,v,t,l,p,seed,direct=False):
    A,B,C,w,_,_=params(u,v,t,l);rng=np.random.default_rng(seed)
    X=rng.integers(0,p,size=(A,B,C,u),dtype=np.int64);Y=rng.integers(0,p,size=(A,B,C,v),dtype=np.int64);Z=rng.integers(0,p,size=(A,B,C,w),dtype=np.int64)
    for i,j,k in product(range(A),range(B),range(C)):
        arms=([(Y[ii,j,k],Z[ii,j,k]) for ii in range(A) if ii!=i],[(X[i,jj,k],Z[i,jj,k]) for jj in range(B) if jj!=j],[(X[i,j,kk],Y[i,j,kk]) for kk in range(C) if kk!=k])
        M=mat(u,v,w,(X[i,j,k],Y[i,j,k],Z[i,j,k]),arms)
        if rank_mod(M,p)!=u*v*w: return False,(i,j,k)
    if direct:
        a,b,c=u*A,v*B,w*C;r=A*B*C
        xx=np.zeros((r,a),dtype=np.int64); yy=np.zeros((r,b),dtype=np.int64); zz=np.zeros((r,c),dtype=np.int64)
        for s,(i,j,k) in enumerate(product(range(A),range(B),range(C))):
            xx[s,i*u:(i+1)*u]=X[i,j,k];yy[s,j*v:(j+1)*v]=Y[i,j,k];zz[s,k*w:(k+1)*w]=Z[i,j,k]
        # Actual uncompressed derivative: independently check every component.
        U=np.einsum('il,tj,tk->ijktl',np.eye(a,dtype=np.int64),yy,zz).reshape(a*b*c,r*a)
        V=np.einsum('ti,jl,tk->ijktl',xx,np.eye(b,dtype=np.int64),zz).reshape(a*b*c,r*b)
        W=np.einsum('ti,tj,kl->ijktl',xx,yy,np.eye(c,dtype=np.int64)).reshape(a*b*c,r*c)
        M=np.concatenate([U,V,W],axis=1)
        rr=rank_mod(M,p); assert rr==a*b*c
        print('DIRECT',a,b,c,'r',r,'p',p,'shape',M.shape,'rank',rr,flush=True)
    return True,(A*B*C,u*v*w)

if __name__=='__main__':
    cases=[]; arith=0
    for u in range(2,10):
        for v in range(u+1,u+13):
            for t in range(1,25):
                for l in range(t+1):
                    x=params(u,v,t,l)
                    if x is None:continue
                    arith+=1
                    A,B,C,w,p0,R=x
                    assert p0>=0 and R>=0 and u*p0+R+v*(B-1)==(u+v-2)*t
                    assert max([t-(B-1)-(p0//(v-1)+(j<p0%(v-1))) for j in range(v-1)])<=R//u
                    if (u<=6 and v<=10 and t<=8 and l>0 and len(cases)<300):cases.append((u,v,t,l))
    # Sample across u and v, plus both ends and the all-odd family.
    cases=sorted(set(cases[::4]+[(2,4,1,0),(3,5,1,0),(3,5,2,0),(3,5,8,3),(3,4,4,1),(4,7,8,1),(5,7,5,0)]))
    cases=[c for c in cases if params(*c) is not None]
    total=0;fail=0;maxdim=0
    for p in (101,1009):
        for c in cases:
            for seed in range(1,21):
                rr,shape=explicit(*c,p,seed)
                if rr==shape[0]:break
                fail+=1
            assert rr==shape[0],(c,p,rr,shape)
            total+=1;maxdim=max(maxdim,shape[0]);print('LOCAL',c,'p',p,'rank',rr,'shape',shape,'seed',seed,flush=True)
    print('ARITHMETIC',arith,'LOCAL',total,'RETRIED',fail,'MAX_ROWS',maxdim,flush=True)
    for c in [(2,3,3,1),(3,5,1,0),(3,4,4,1),(3,5,8,3)]:
        A,B,C,w,_,_=params(*c)
        p=1009
        for seed in range(1,31):
            ok,info=grid(*c,p,seed,direct=(A*B*C*c[0]*c[1]*w<=1000))
            if ok:break
            print('GRID_RETRY',c,seed,info,flush=True)
        assert ok,(c,info)
        print('GRID',c,'dims',(c[0]*A,c[1]*B,w*C),'points',A*B*C,'cells/rank',info,'p',p,'seed',seed,flush=True)
