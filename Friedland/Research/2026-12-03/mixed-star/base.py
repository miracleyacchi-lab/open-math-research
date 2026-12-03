"""Exact modular tests of mixed-pair degeneration, no network."""
import argparse
import numpy as np
from scipy.optimize import linear_sum_assignment
try:
    from numba import njit
except ImportError:
    def njit(f): return f
@njit
def echelon(A,p,inv,reduce=True):
    A=A.copy()%p
    h=0
    piv=np.empty(min(A.shape),np.int64)
    for j in range(A.shape[1]):
        if h==A.shape[0]:break
        z=h
        while z<A.shape[0] and A[z,j]==0:z+=1
        if z==A.shape[0]:continue
        if z!=h:
            for k in range(A.shape[1]):A[h,k],A[z,k]=A[z,k],A[h,k]
        v=inv[A[h,j]]
        for k in range(j,A.shape[1]):A[h,k]=A[h,k]*v%p
        for i in range(0 if reduce else h+1,A.shape[0]):
            if i==h:continue
            v=A[i,j]
            if v:
                for k in range(j,A.shape[1]):A[i,k]=(A[i,k]-v*A[h,k])%p
        piv[h]=j;h+=1
    return A,piv[:h]
INV={}
def red(A,p,reduce=True):
    if p not in INV:INV[p]=np.array([0]+[pow(i,-1,p) for i in range(1,p)],np.int64)
    return echelon(np.asarray(A,dtype=np.int64),p,INV[p],reduce)
def rank(A,p):return len(red(A,p,False)[1])
def null(A,p):
    A=np.asarray(A,dtype=np.int64);R,ids=red(A,p);other=np.setdiff1d(np.arange(A.shape[1]),ids)
    N=np.zeros((A.shape[1],len(other)),np.int64)
    N[other,np.arange(len(other))]=1
    N[ids,:]=-R[:len(ids),other]%p
    assert not np.any(A@N%p)
    return N

def params(a,b):
    s=a+b-2;r=(a-2)*(b-2)+1
    assert r%(2*s-1)==0
    l=r//(2*s-1);c=l*s
    assert a<=b<=c<=(a-1)*(b-1)
    return s,r,l,c

def plan(a,b):
    s,r,l,c=params(a,b);sizes=[1]*l+[2]*(c-l)
    G=[];start=0
    for size in sizes:G.append(list(range(start,start+size)));start+=size
    assert start==r
    k=(s-1)//2;ds=list(range(l,c));O={h:ds[h*k:(h+1)*k] for h in range(l)}
    remain=ds[l*k:];odd=[h for h,m in enumerate(sizes) if ((s-1) if m==1 else 1)%2]
    targets=list(zip(odd[::2],odd[1::2]));assert len(remain)==len(targets)
    A=np.array([[g not in H for H in targets] for g in remain],np.int64)
    ii,jj=linear_sum_assignment(A,maximize=True);assert A[ii,jj].all()
    M={remain[i]:targets[j] for i,j in zip(ii,jj)}
    for h in range(c):O.setdefault(h,[])
    P={}
    for g,(h,k2) in M.items():P[h]=(g,k2);P[k2]=(g,h)
    for h,src in O.items():
        deficit=(s-1) if h<l else 1
        assert 2*len(src)+(h in P)==deficit
        A=a-sizes[h];B=b-sizes[h]-(3 if h in P else 0)
        assert (A//2)*(B//2)>=len(src) and (h not in P or A>=2 and B>=0)
    assert len(set(sum(O.values(),[]))|set(M))==c-l
    return G,O,M,P

def evalrow(x,y):return np.outer(x,y).ravel()
def scalar(X,Y):return np.einsum('ri,rj->rij',X,Y).reshape(len(X),-1)
def marks(X,Y,T):
    a=X.shape[1];b=Y.shape[1]
    return np.vstack([np.vstack((np.kron(np.eye(a,dtype=np.int64),Y[i][None,:]),np.kron(X[i][None,:],np.eye(b,dtype=np.int64)))) for i in T])
def ordinary_rows(X,Y,G,src):
    return [evalrow(X[i],Y[j]) for g in src for i in G[g] for j in G[g] if i!=j]

def normalized_rows(X,Y,G,O,h,g,other,ui,uj,which):
    i,j=G[g];p2=G[other][0];xs=X.copy()
    xs[i]=ui if which==0 else X[p2]
    xs[j]=X[p2] if which==0 else uj
    return np.vstack([marks(X,Y,G[h]),scalar(xs,Y),*ordinary_rows(X,Y,G,O[h])]),evalrow(X[p2],Y[i if which==0 else j])

def verify_limits(a,b,p,seed):
    G,O,M,P=plan(a,b);r=sum(map(len,G));rng=np.random.default_rng(seed);chosen={}
    for g,(h,k) in M.items():chosen.setdefault((len(G[h]),len(G[k])),(g,h,k))
    for g,h,k in chosen.values():
        i,j=G[g];p1,p2=G[h][0],G[k][0]
        for trial in range(1,9):
            X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
            u,v=rng.integers(0,p,(2,a),dtype=np.int64)
            A,e=normalized_rows(X,Y,G,O,h,g,k,u,v,0)
            B,f=normalized_rows(X,Y,G,O,k,g,h,u,v,1)
            H=null(A,p);K=null(B,p)
            if H.shape[1]==K.shape[1]==1 and int((e@H%p)[0]) and int((f@K%p)[0]):break
        else:raise AssertionError(('limit',a,b,p,h,k))
        assert rank(np.vstack([A,e]),p)==a*b and rank(np.vstack([B,f]),p)==a*b
        X0=X.copy();X0[i]=X[p1];X0[j]=X[p2]
        E=np.vstack([evalrow(X0[i],Y[j]),evalrow(X0[j],Y[i])]);C=E@np.hstack([H,K])%p
        assert C[0,0]==C[1,1]==0 and rank(C,p)==2
        good=[]
        for eps in (1,2,3):
            Xe=X.copy();Xe[i]=(X[p1]+eps*u)%p;Xe[j]=(X[p2]+eps*v)%p
            Ws=[null(np.vstack([marks(Xe,Y,G[t]),scalar(Xe,Y),*ordinary_rows(Xe,Y,G,O[t])]),p) for t in (h,k)]
            if [W.shape[1] for W in Ws]==[1,1]:
                D=np.vstack([evalrow(Xe[i],Y[j]),evalrow(Xe[j],Y[i])])@np.hstack(Ws)%p
                if rank(D,p)==2:good.append(eps)
        assert good
        print('LIMIT',dict(a=a,b=b,p=p,receiver_sizes=(len(G[h]),len(G[k])),normalized_ranks=(a*b,a*b),det=int((C[0,0]*C[1,1]-C[0,1]*C[1,0])%p),finite_eps=good,attempt=trial),flush=True)
    return len(chosen)

def first_order(X,Y,G,O,M,p):
    r,a=X.shape;b=Y.shape[1];s=a+b-2;D=a*b-r;c=len(G)
    V=null(scalar(X,Y),p)
    if V.shape[1]!=D:return None
    W=[];U=[]
    for i in range(r):
        Q=marks(X,Y,[i])@V%p
        if rank(Q,p)!=s:return None
        U.append(Q)
    for I in G:
        H=null(np.vstack([U[i] for i in I]),p)
        expected=(a-len(I))*(b-len(I))-(r-len(I))
        if H.shape[1]!=expected:return None
        W.append(V@H%p)
        # Independently check the cross relations are a basis of all left relations:
        if len(I)==2:
            i,j=I
            # actual literal row functional identities; independence in V*
            assert rank(np.vstack([evalrow(X[i],Y[j]),evalrow(X[j],Y[i])])@V%p,p)==2
    offsets=np.cumsum([0]+[H.shape[1] for H in W]);deficit=offsets[-1];rows=[]
    for h,src in O.items():
        for e in ordinary_rows(X,Y,G,src):
            v=np.zeros(deficit,np.int64);v[offsets[h]:offsets[h+1]]=e@W[h]%p;rows.append(v)
    for g,(h,k) in M.items():
        i,j=G[g]
        for e in [evalrow(X[i],Y[j]),evalrow(X[j],Y[i])]:
            v=np.zeros(deficit,np.int64)
            for t in (h,k):v[offsets[t]:offsets[t+1]]=e@W[t]%p
            rows.append(v)
    S=np.array(rows,dtype=np.int64);assert S.shape==(deficit,deficit)
    return deficit,rank(S,p),S

def literal(X,Y,Z,p):
    a=X.shape[1];b=Y.shape[1];c=Z.shape[1];E=[np.eye(k,dtype=np.int64) for k in (a,b,c)];R=[]
    for x,y,z in zip(X,Y,Z):
        R.extend(np.einsum('i,j,k->ijk',e,y,z).ravel() for e in E[0])
        R.extend(np.einsum('i,j,k->ijk',x,e,z).ravel() for e in E[1])
        R.extend(np.einsum('i,j,k->ijk',x,y,e).ravel() for e in E[2])
    return rank(np.array(R),p)

def global_case(a,b,p,seed,do_literal=False):
    G,O,M,P=plan(a,b);r=sum(map(len,G));c=len(G);rng=np.random.default_rng(seed)
    for trial in range(1,9):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        f=first_order(X,Y,G,O,M,p)
        if f is not None and f[0]==f[1]:break
        print('RETRY_GLOBAL',a,b,p,trial,None if f is None else f[:2],flush=True)
    else:raise AssertionError(('global',a,b,p))
    D,got,S=f;Z0=np.zeros((r,c),np.int64);Z1=Z0.copy()
    for g,I in enumerate(G):Z0[I,g]=1
    for h,src in O.items():
        for g in src:Z1[G[g][0],h]=1
    for g,H in M.items():Z1[G[g][0],list(H)]=1
    print('GLOBAL',dict(shape=(a,b,c),r=r,p=p,ordinary=sum(map(len,O.values())),mixed=len(M),initial_corank=D,projected_rank=got,full_rank=a*b*c,attempt=trial),flush=True)
    np.savez_compressed(f'projected_{a}_{b}_{c}_{p}.npz',X=X,Y=Y,Z0=Z0,Z1=Z1,p=p)
    if do_literal:
        for eps in (1,2,3,4,5):
            Z=(Z0+eps*Z1)%p;v=literal(X,Y,Z,p)
            print('LITERAL',dict(shape=(a,b,c),p=p,eps=eps,rank=v),flush=True)
            if v==a*b*c:break
        else:raise AssertionError('literal')
        np.savez_compressed(f'witness_{a}_{b}_{c}_{p}.npz',X=X,Y=Y,Z=Z,p=p)
    return D

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--mode',choices=['limits','global'],required=True);args=p.parse_args();count=0
    for prime in (1009,1013):
        for a,b in [(5,10),(6,7),(9,13),(7,27),(10,30)]:
            if args.mode=='limits':count+=verify_limits(a,b,prime,20261203+a*10000+b*100+prime)
            else:global_case(a,b,prime,2026120300+a*10000+b*100+prime,a*b<55);count+=1
    print('SUMMARY',args.mode,count,flush=True)
