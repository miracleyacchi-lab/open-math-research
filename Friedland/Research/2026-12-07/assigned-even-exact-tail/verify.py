"""Exact modular audit of the pole/paired-core tail proof. No float rank.
Constructs the literal reduced mixed-arm map from actual rank-one triples,
and separately checks the combinatorial leading-pole certificate.
"""
import numpy as np
from numba import njit
from math import ceil
import sys

@njit
def rank_mod(A,p):
    A=A.copy()%p
    m,n=A.shape;r=0
    inv=np.zeros(p,np.int64);inv[1]=1
    for i in range(2,p): inv[i]=p-(p//i)*inv[p%i]%p
    for j in range(n):
        if r==m:break
        t=r
        while t<m and A[t,j]==0:t+=1
        if t==m:continue
        if t!=r:
            for c in range(j,n):A[t,c],A[r,c]=A[r,c],A[t,c]
        z=inv[A[r,j]]
        for c in range(j,n):A[r,c]=A[r,c]*z%p
        for t in range(r+1,m):
            z=A[t,j]
            if z:
                A[t,j]=0
                for c in range(j+1,n):A[t,c]=(A[t,c]-z*A[r,c])%p
        r+=1
    return r

def invmod(A,p):
    A=np.asarray(A,np.int64);n=A.shape[0]
    H=np.c_[A,np.eye(n,dtype=np.int64)]%p
    for i in range(n):
        z=np.flatnonzero(H[i:,i]);
        if not len(z):return None
        j=i+z[0];H[[i,j]]=H[[j,i]]
        H[i]=H[i]*pow(int(H[i,i]),-1,p)%p
        a=H[:,i].copy();a[i]=0;H=(H-a[:,None]*H[i])%p
    return H[:,n:]

def flatten(u,v):return np.outer(u,v).reshape(-1)[1:]
def core_rows(d,p,components=True):
    # F_i evaluated at two independent directions (1,theta), theta=1,2.
    # mixed x=(0,1), so F(x)=f_2-f_1. y*=z*=e_0.
    s=d+1;n=d*d-1;A=np.zeros((2*(d-1),2*s*n),np.int64)
    for i in range(s):
        for j in range(1,d):
            for c,sgn in ((0,-1),(1,1)):
                A[j-1,(2*i+c)*n+j*d-1]=sgn
                A[d-1+j-1,(2*i+c)*n+j-1]=sgn
    return A%p

def plan(d):
    s=d+1;N=d*d-1
    if d%2:
        out=[(i,c,N//2,None) for i in range(s) for c in (0,1)]
        i,c,_,_=out[-1];out[-1]=(i,c,(d-1)**2//2+1,'small')
    else:
        out=[(i,c,N//2,None) for i in range(s) for c in (0,1)]
        idx=2*2 # primary pair 2, component 0
        out[idx]=(2,0,N//2+3,'primary')
    assert sum(x[2] for x in out)==s*d*d-2*d+1
    assert all(x[2]>=s for x in out)
    return out

def lines(d):
    # For d even, all components except primary have a prescribed residual line.
    s=d+1;primary=(2,0);res={(0,0),(1,0),(3,0)}
    other=[(i,c) for i in range(s) for c in (0,1) if (i,c)!=primary and (i,c) not in res]
    assert len(other)==2*(d-1)
    L={}
    for i,c in res|set(other):
        A=np.zeros((d,d),np.int64);A[1,1]=A[2,2]=1;L[i,c]=A
    for j,key in enumerate(other):
        if j<d-1:L[key][j+1,0]=1
        else:L[key][0,j-(d-1)+1]=1
    return L,res

def constrained_pair(rng,d,p,L):
    for _ in range(100):
        u=rng.integers(p,size=d,dtype=np.int64);v=rng.integers(p,size=d,dtype=np.int64)
        if L is not None:
            t=u@L%p;nz=np.flatnonzero(t)
            if not len(nz):continue
            j=int(nz[0]);v[j]=(v[j]-int(t@v)*pow(int(t[j]),-1,p))%p
            assert int(u@L@v)%p==0
        if np.any(u) and np.any(v):return u,v
    raise AssertionError('pair')

def matchings(d,k,tag,i):
    s=d+1
    if tag!='primary':
        offsets=[j-i for j in range(s) if j!=i]
        return [(t,(t+offsets[0])%k) for t in range(k)], [((h-offsets[1])%k,h) for h in range(k)],[]
    assert i==2 and d%2==0
    H=d*d//4;R=[0,H+1];A=[];B=[]
    # Each consecutive interval is tiled by triples and quadruples.
    sizes=next([3]*x+[4]*y for x in range(H//3+1) for y in range(H//4+1) if 3*x+4*y==H)
    for lo in (1,H+2):
        t=lo
        for n in sizes:
            if n==3:
                perm1=[1,2,0];perm2=[2,0,1]
            else:
                perm1=[1,0,3,2];perm2=[2,3,0,1]
            A.extend((t+j,t+perm1[j]) for j in range(n))
            B.extend((t+j,t+perm2[j]) for j in range(n))
            t+=n
        assert t==lo+H
    assert len(A)==len(B)==2*H and not set(A)&set(B)
    return A,B,R

def audit_leading(d,p,seed):
    rng=np.random.default_rng(seed);s=d+1;N=d*d-1;rows=[core_rows(d,p)];L,res=lines(d) if d%2==0 else ({},set())
    matches=0
    for i,c,k,tag in plan(d):
        A,B,R=matchings(d,k,tag,i);edges=A+B;assert len(set(edges))==len(edges)
        assert all(any((t+j-i)%k==h for j in range(s) if j!=i) for t,h in edges)
        matches+=len(edges)
        if tag=='small':
            target=(d-1)**2
            P=np.array([j*d+l-1 for j in range(1,d) for l in range(1,d)])
        elif tag=='primary' or d%2:target=N;P=None
        else:target=N-1;P=None
        # Selected evaluation witnesses, and actual basis constraints on the full edge set.
        for attempt in range(100):
            # Sample rank-one points in the full kernel hyperplane when prescribed.
            U={};V={}
            for t in range(k):
                for j in range(s):
                    if j==i:continue
                    h=(t+j-i)%k;u,v=constrained_pair(rng,d,p,L.get((i,c)))
                    U[t,h]=u;V[t,h]=v
            ok=True
            e0=np.eye(d,dtype=np.int64)[:,0]
            for t in range(k):
                js=[(t,(t+j-i)%k) for j in range(s) if j!=i]
                v=invmod(np.stack([V[e] for e in js],axis=1),p)
                if v is None or np.any((v@e0%p)==0):ok=False;break
            if not ok:continue
            for h in range(k):
                js=[((h+i-j)%k,h) for j in range(s) if j!=i]
                u=invmod(np.stack([U[e] for e in js],axis=1),p)
                if u is None or np.any((u@e0%p)==0):ok=False;break
            if not ok:continue
            Z=np.stack([flatten(U[e],V[e]) for e in edges])%p
            if rank_mod(Z if P is None else Z[:,P],p)==target:break
        else:raise AssertionError(('leading retry limit',d,p,i,c,tag))
        H=np.zeros((len(edges),2*s*N),np.int64);H[:,(2*i+c)*N:(2*i+c+1)*N]=Z;rows.append(H)
        if tag=='primary':
            # Each selected pole edge of a SECONDARY pair affects exactly
            # its assigned reserved output, even if its reverse is an edge.
            assert len(R)==2;C=[(t+i)%k for t in R]
            wanted=[('y',R[0],0),('y',R[1],1),('z',C[0],3)]
            for axis,idx,j in wanted:
                j2=next(x for x in range(s) if x not in (i,j))
                if axis=='y':t=idx;h=(t+j2-j)%k
                else:t=(idx-j2)%k;h=(idx-j)%k
                outs={('y',t),('z',(h+j)%k)}
                if any((h+x-j)%k==t for x in range(s) if x!=j):outs|={('y',h),('z',(t+j)%k)}
                reserved={('y',x) for x in R}|{('z',x) for x in C}
                assert outs&reserved=={(axis,idx)}
                # Secondary scalar evaluation nonzero on its chosen line.
                key=(j,0);assert key in res
                for _ in range(100):
                    u,v=constrained_pair(rng,d,p,None)
                    if int(u@L[key]@v)%p:break
                else:raise AssertionError('secondary')
                H=np.zeros((1,2*s*N),np.int64);H[0,2*j*N:(2*j+1)*N]=flatten(u,v);rows.append(H)
    J=np.concatenate(rows);r=rank_mod(J,p);assert r==2*s*N,(d,p,J.shape,r)
    print('LEADING',p,'d',d,'rows',J.shape[0],'rank',r,'matched',matches,flush=True)

def actual_block(d,k,p,rng,used):
    """Literal quotient basis and 2x2 inverse for every actual external point.
    Actual slopes, y and z tails. No independent-output assumption.
    Columns are F_i in standard first-axis basis, excluding F_i(e0,e0).
    """
    s=d+1;N=d*d-1;e0=np.eye(d,dtype=np.int64)[0]
    for att in range(100):
        U=rng.integers(p,size=(s,k,d),dtype=np.int64);V=rng.integers(p,size=(s,k,d),dtype=np.int64)
        bu={};bv={};ok=True
        for i in range(s):
            js=[j for j in range(s) if j!=i]
            for t in range(k):
                A=np.stack([V[j,t]-V[i,(t+j-i)%k] for j in js],axis=1)%p
                B=invmod(A,p)
                if B is None:ok=False;break
                bv[i,t]=B@e0%p
                A=np.stack([U[j,(t+i-j)%k]-U[i,(t+i-j)%k] for j in js],axis=1)%p
                B=invmod(A,p)
                if B is None:ok=False;break
                bu[i,t]=B@e0%p
            if not ok:break
        if ok:break
    else:raise AssertionError('tails')
    tau=np.zeros((s,k),np.int64)
    for i in range(s):
        avail=np.array([x for x in range(p) if x not in used[i]],np.int64)
        tau[i]=rng.choice(avail,size=k,replace=False);used[i].update(tau[i].tolist())
    J=np.zeros((2*k,2*s*N),np.int64)
    # x*= (0,1) in every pair, so w_tau(x*)=1. H evaluated at (1,tau_h).
    for i in range(s):
        js=[j for j in range(s) if j!=i];t0=2*i*N
        for t in range(k):
            # The correction from evaluating on STANDARD head coordinates.
            J[t,t0+N:t0+2*N]-=flatten(U[i,t],e0)
            J[k+(t+i)%k,t0+N:t0+2*N]-=flatten(e0,V[i,t])
            for l,j in enumerate(js):
                h=(t+j-i)%k;den=pow(int((tau[i,h]-tau[i,t])%p),-1,p)
                du=(U[j,t]-U[i,t])%p;dv=(V[j,t]-V[i,h])%p;v=flatten(du,dv)%p
                w=-int(bv[i,t][l])*den%p;z=int(bu[i,h][l])*den%p
                J[t,t0:t0+N]+=w*v;J[t,t0+N:t0+2*N]+=(w*int(tau[i,h])%p)*v
                J[k+(h+i)%k,t0:t0+N]+=z*v;J[k+(h+i)%k,t0+N:t0+2*N]+=(z*int(tau[i,t])%p)*v
    return J%p,att

def audit_actual(d,p,seed):
    s=d+1;N=d*d-1;rng=np.random.default_rng(seed);used=[set() for _ in range(s)]
    # Standard first-axis coefficients; only F_i(x*)=second component.
    core=np.zeros((2*(d-1),2*s*N),np.int64)
    for i in range(s):
        for j in range(1,d):
            core[j-1,(2*i+1)*N+j*d-1]=1
            core[d-1+j-1,(2*i+1)*N+j-1]=1
    blocks=[core];retry=0
    for i,c,k,tag in plan(d):
        J,t=actual_block(d,k,p,rng,used);retry+=t;blocks.append(J)
    A=np.concatenate(blocks);r=rank_mod(A,p);m=s*d*d-d+1
    assert A.shape==(2*s*N+2,2*s*N)
    assert r==2*s*N,(d,p,r,A.shape)
    assert (s*m*m+m+d-1)//(m+d)==s*(m-d)+1
    print('ACTUAL',p,'d',d,'format',(2*s,m,m),'r',s*(m-d)+1,'shape',A.shape,'rank',r,'basis_retries',retry,flush=True)

if __name__=='__main__':
    ds=list(map(int,sys.argv[1:])) or [4,5,6,7]
    for p in (1009,1013):
        for d in ds:
            audit_leading(d,p,7281+d)
            audit_actual(d,p,9081+d)
    print('ALL_CHECKS',len(ds)*2,'leading and actual',flush=True)
