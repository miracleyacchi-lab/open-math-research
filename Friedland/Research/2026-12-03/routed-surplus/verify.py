"""Exact GF(p) regressions; proofs, not sampling, justify the general result."""
import sys
import numpy as np
from itertools import combinations
from base import rank, null
from numba import njit

@njit(cache=True)
def fast_rank(M,p):
    M=M.copy()%p; h=0
    for j in range(M.shape[1]):
        if h==M.shape[0]: break
        i=h
        while i<M.shape[0] and M[i,j]==0: i+=1
        if i==M.shape[0]: continue
        for k in range(j,M.shape[1]):
            u=M[i,k]; M[i,k]=M[h,k]; M[h,k]=u
        q=p-2;v=1;x=M[h,j]
        while q:
            if q%2: v=v*x%p
            x=x*x%p;q//=2
        for i in range(h+1,M.shape[0]):
            w=M[i,j]*v%p
            if w:
                M[i,j]=0
                for k in range(j+1,M.shape[1]): M[i,k]=(M[i,k]-w*M[h,k])%p
        h+=1
    return h

def Q(a,b,r,m):return (a-m)*(b-m)-(r-m)
def delta(a,b,r,m):return max(0,Q(a,b,r,m))
def ell(a,b,r,m):return max(0,-Q(a,b,r,m))
def labels(ms,offset=0):
    z=np.cumsum([offset]+list(ms));return [np.arange(z[g],z[g+1]) for g in range(len(ms))]

def star_masks(a,b,r,ms,extra):
    M=sum(ms);channels=[('c',v) for v in range(M,b)]+[('r',v) for v in range(M,a)];masks=[]
    for g,m in enumerate(ms):
        assert len(extra[g])==m-1 and sum(extra[g])==ell(a,b,r,m)<=len(channels)
        z=0
        for j,cnt in enumerate(extra[g]):
            for _ in range(cnt):
                side,v=channels[z];z+=1;masks.append((g,j,m-1,side,v))
    return masks

def check_spec(a,b,r,ms,routes,masks):
    M=sum(ms);assert a>=3 and b>=3 and r<=a*b-a-b+2 and M<=min(a,b,r)
    assert len(ms)==len(routes) and len(masks)<=r-M
    used=set();counts=[0]*len(ms);budget=[0]*len(ms)
    for g,m in enumerate(ms):
        assert len(routes[g])==m-1
        for j,h in enumerate(routes[g]):
            assert g!=h and delta(a,b,r,ms[h])>0
            budget[h]+=2*(m-1-j)
    for g,i,j,side,v in masks:
        assert 0<=i<j<ms[g] and side in ('r','c') and M<=v<(a if side=='r' else b)
        for e in (i,j):
            key=(g,side,v,e);assert key not in used;used.add(key)
        counts[g]+=1;budget[routes[g][i]]+=1
    assert counts==[ell(a,b,r,m) for m in ms]
    return budget

def data(a,b,r,p,rng,ms=None,masks=None):
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    if ms is not None:
        G=labels(ms);M=sum(ms)
        X[:M]=np.eye(a,dtype=np.int64)[:M];Y[:M]=np.eye(b,dtype=np.int64)[:M]
        for h,(g,i,j,side,v) in enumerate(masks,M):
            i,j=G[g][i],G[g][j];X[h]=0;Y[h]=0
            if side=='c':X[h,[i,j]]=1;Y[h,v]=1
            else:X[h,v]=1;Y[h,[i,j]]=1
    return X,Y

def V_of(X,Y,p):
    V=null(np.einsum('ri,rj->rij',X,Y).reshape(len(X),-1),p)
    assert V.shape[1]==X.shape[1]*Y.shape[1]-len(X)
    return V

def U_of(X,Y,V,p,indices=None):
    a=X.shape[1];b=Y.shape[1]
    if indices is None:indices=range(len(X))
    # Literal contractions, no generic individual rank assumed at masked point.
    return {i:np.vstack([np.kron(np.eye(a,dtype=np.int64),Y[i].reshape(1,-1)),np.kron(X[i].reshape(1,-1),np.eye(b,dtype=np.int64))])@V%p for i in indices}

def cluster(X,Y,V,U,G,routes,tau,p):
    a=X.shape[1];b=Y.shape[1];r=len(X);ms=list(map(len,G));W=[];L=[]
    for ids in G:
        P=np.vstack([U[i] for i in ids]);W.append(null(P,p));L.append(null(P.T,p).T)
    assert [w.shape[1] for w in W]==[delta(a,b,r,m) for m in ms]
    blocks=[]
    for g,ids in enumerate(G):
        row=[]
        for h,w in enumerate(W):
            Z=np.vstack([((pow(tau,j,p) if j<len(routes[g]) and routes[g][j]==h else 0)*U[i])%p for j,i in enumerate(ids)])
            row.append((L[g]@Z%p)@w%p)
        blocks.append(row)
    return rank(np.block(blocks),p),W

def mask_limit(X,Y,V,W,ms,routes,masks,p,budget):
    a=X.shape[1];b=Y.shape[1];r=len(X);G=labels(ms);M=sum(ms);t=r-M
    coords=[(i,j) for i in range(a) for j in range(b) if not(i==j and i<M)]
    L=np.einsum('ri,rj->rij',X[M:],Y[M:]);L=np.array([L[:,i,j] for i,j in coords]).T
    for g,ids in enumerate(G):
        allowed=[h for h,(i,j) in enumerate(coords) if i not in ids and j not in ids]
        assert rank(L[:,allowed],p)==t-ell(a,b,r,ms[g])
    E=[[] for _ in G]
    for g,ids in enumerate(G):
        for i,j in combinations(range(len(ids)),2):
            h=routes[g][i];u,v=ids[i],ids[j];E[h].extend([u*b+v,v*b+u])
    for g,i,j,side,v in masks:
        u=G[g][i];h=routes[g][i];E[h].append(u*b+v if side=='c' else v*b+u)
    actual=[]
    for h,rows in enumerate(E):
        assert len(rows)==budget[h];actual.append(rank((V@W[h]%p)[rows,:],p))
    assert actual==[min(delta(a,b,r,m),k) for m,k in zip(ms,budget)]
    return sum(actual)

def sample(a,b,r,ms,routes,masks,p,rng,tag):
    budget=check_spec(a,b,r,ms,routes,masks);want=sum(min(delta(a,b,r,m),k) for m,k in zip(ms,budget));G=labels(ms)
    for masked in (True,False):
        X,Y=data(a,b,r,p,rng,ms if masked else None,masks if masked else None)
        V=V_of(X,Y,p);U=U_of(X,Y,V,p,range(sum(ms)));gain,W=cluster(X,Y,V,U,G,routes,3,p)
        assert gain>=want,(tag,p,masked,gain,want)
        if masked:assert mask_limit(X,Y,V,W,ms,routes,masks,p,budget)==want
        print('LOCAL',tag,(a,b,r),'p',p,'masked',masked,'ms',ms,'ell',[ell(a,b,r,m) for m in ms],'budget',budget,'lower',want,'actual',gain,flush=True)
    return 2

def literal_jac(X,Y,Z,p):
    a=X.shape[1];b=Y.shape[1];c=Z.shape[1];E=[np.eye(k,dtype=np.int64) for k in (a,b,c)];rows=[]
    for x,y,z in zip(X,Y,Z):
        rows.extend(np.einsum('i,j,k->ijk',v,y,z).ravel() for v in E[0]);rows.extend(np.einsum('i,j,k->ijk',x,v,z).ravel() for v in E[1]);rows.extend(np.einsum('i,j,k->ijk',x,y,v).ravel() for v in E[2])
    return fast_rank(np.asarray(rows),p)

def global_test(a,b,p,rng,do_literal):
    s=a+b-2;assert s%3==0;u=s//3;assert a*b%7==0;L=a*b//7-u;c=3*L;r=7*L
    assert a>=7 and b>=a and u>=6 and b<=c<=(a-1)*(b-1) and r*(s+c)==a*b*c
    ms=[2,2,3];routes=[[1],[0],[0,1]];masks=star_masks(a,b,r,ms,[[0],[0],[u-4,u-2]])
    assert check_spec(a,b,r,ms,routes,masks)==[u+2,u+2,0]
    X,Y=data(a,b,r,p,rng);V=V_of(X,Y,p);U=U_of(X,Y,V,p);Z0=np.zeros((r,c),dtype=np.int64);Z1=Z0.copy();gain=deficit=0
    for l in range(L):
        G=labels(ms,7*l);k,W=cluster(X,Y,V,U,G,routes,3,p);d=sum(w.shape[1] for w in W);assert k==d==2*u+4;gain+=k;deficit+=d
        for g,ids in enumerate(G):
            Z0[ids,3*l+g]=1
            for j,h in enumerate(routes[g]):Z1[ids[j],3*l+h]=pow(3,j,p)
    print('GLOBAL',a,b,c,r,'p',p,'clusters',L,'initial_corank',deficit,'gain',gain,flush=True)
    if do_literal:
        for eps in (1,2,3,5):
            got=literal_jac(X,Y,(Z0+eps*Z1)%p,p)
            print('LITERAL',a,b,c,r,'p',p,'eps',eps,'rank',got,'target',a*b*c,flush=True)
            if got==a*b*c:break
        else:raise AssertionError('literal witness failed')
        np.savez(f'witness_{a}_{b}_{c}_p{p}.npz',X=X,Y=Y,Z=(Z0+eps*Z1)%p,p=p)
    return L,int(do_literal)

def main():
    specs=[]
    for a,b in [(7,13),(7,16),(8,21),(14,15),(14,18)]:
        s=a+b-2;u=s//3;r=a*b-7*u;ms=[2,2,3];routes=[[1],[0],[0,1]]
        specs.append((a,b,r,ms,routes,star_masks(a,b,r,ms,[[0],[0],[u-4,u-2]]),'2-2-3'))
    patterns=[(10,12,[1,2,4],[[],[0],[0,1,0]]),(11,13,[2,2,4],[[1],[0],[0,1,1]]),(12,12,[1,3,4],[[],[0,0],[0,1,0]]),(14,15,[2,2,5],[[1],[0],[0,1,0,1]])]
    for a,b,ms,routes in patterns:
        M=sum(ms);C=a+b-2*M
        for r in range(M,a*b-a-b+3):
            if any(delta(a,b,r,ms[h])<=0 for row in routes for h in row):continue
            es=[ell(a,b,r,m) for m in ms]
            if es[-1]<=b-M or sum(es)>r-M or any(e>C*(m//2) for m,e in zip(ms,es)):continue
            channels=[('c',v) for v in range(M,b)]+[('r',v) for v in range(M,a)];masks=[]
            for g,(m,e) in enumerate(zip(ms,es)):
                for v,(side,col) in enumerate(channels):
                    perm=np.roll(np.arange(m),v%m)
                    for l in range(m//2):
                        i,j=sorted((int(perm[2*l]),int(perm[2*l+1])))
                        if e:masks.append((g,i,j,side,col));e-=1
                assert e==0
            check_spec(a,b,r,ms,routes,masks);specs.append((a,b,r,ms,routes,masks,'matchings'));break
    assert any(tag=='matchings' for *_,tag in specs)
    local=clusters=literals=0
    for p in (1009,1013):
        rng=np.random.default_rng(2026120310+p)
        for a,b,r,ms,routes,masks,tag in specs:local+=sample(a,b,r,ms,routes,masks,p,rng,tag)
        for a,b in [(7,13),(7,16),(8,21),(14,15),(14,18)]:
            z,w=global_test(a,b,p,rng,'--literal' in sys.argv and (a,b)==(7,13));clusters+=z;literals+=w
    print('SUMMARY',dict(local_checks=local,global_clusters=clusters,literal_full=literals),flush=True)

if __name__=='__main__':main()
