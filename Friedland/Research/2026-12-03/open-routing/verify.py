"""Exact finite-field regression of open suffix routing (not a proof by sampling)."""
import numpy as np
from base import rank,null
from itertools import combinations

def raw(a,b,r,t):return (a-t)*(b-t)-(r-t)
def delta(a,b,r,t):return max(0,raw(a,b,r,t))
def ell(a,b,r,t):return max(0,-raw(a,b,r,t))
def intervals(ms):
    z=np.cumsum([0]+list(ms));return [list(range(z[i],z[i+1])) for i in range(len(ms))]
def U_of(X,Y,V,p):
    a,b=X.shape[1],Y.shape[1]
    return [np.vstack((np.kron(np.eye(a,dtype=np.int64),y[None,:]),np.kron(x[None,:],np.eye(b,dtype=np.int64))))@V%p for x,y in zip(X,Y)]
def makeV(X,Y,p):return null(np.einsum('ri,rj->rij',X,Y).reshape(len(X),-1),p)
def groupW(U,I,D,p):
    return null(np.vstack([U[i] for i in I]) if I else np.zeros((0,D),dtype=np.int64),p)
def evalrow(x,y,V,p):return np.outer(x,y).ravel()@V%p

def local(a,b,r,n,ms,bins,p,seed):
    """Receiver h plus involved source suffixes; independent marked y only.
    bins[g] are zero-based indices actually routed to h, and min=0 in trimmed sources.
    """
    rng=np.random.default_rng(seed);s=a+b-2;D=a*b-r
    assert D>=s and delta(a,b,r,n)>0 and all(0<=j<m-1 for m,J in zip(ms,bins) for j in J)
    G=intervals([n]+ms);M=n+sum(ms);B=b-M
    es=[ell(a,b,r,m) for m in ms];L=sum(es)
    cap=min(a-max(ms),(a-n)//2)
    assert a-n>=max(ms) and M<=min(b,r) and L<=r-M
    assert all(e<=B for e in es) and L<=cap*B
    masks=[];v=0;budget=0
    for g,(I,Js) in enumerate(zip(G[1:],bins)):
        m=len(I)
        for j in range(m-1):
            inc=ell(a,b,r,m-j)-ell(a,b,r,m-j-1)
            if j in Js:budget+=2*(m-j-1)+inc
            for _ in range(inc):
                masks.append((g,j,I[j],I[-1],M+v%B));v+=1
    assert len(masks)==L
    for attempt in range(15):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
        Y[:M]=np.eye(b,dtype=np.int64)[:M]
        for h,(g,j,i,k,w) in enumerate(masks,M):
            X[h]=(X[i]+X[k])%p;Y[h]=0;Y[h,w]=1
        V=makeV(X,Y,p)
        if V.shape[1]!=D:continue
        U=U_of(X[:M],Y[:M],V,p);W=groupW(U,G[0],D,p)
        if W.shape[1]!=delta(a,b,r,n):continue
        extras=[];actual=[];suffix_checks=0;ok=True
        for g,(I,Js) in enumerate(zip(G[1:],bins)):
            m=len(I)
            for j in range(m):
                R=I[j+1:];WR=groupW(U,R,D,p);WS=groupW(U,I[j:],D,p)
                if WR.shape[1]!=delta(a,b,r,len(R)) or WS.shape[1]!=delta(a,b,r,len(R)+1):ok=False;break
                suffix_checks+=1
                if j not in Js:continue
                # Left annihilator of U_i(W_R), exact quotient equations.
                E=null((U[I[j]]@WR%p).T,p).T@U[I[j]]%p
                B_j=s+WS.shape[1]-WR.shape[1]
                if rank(E,p)!=B_j:ok=False;break
                actual.append(E@W%p)
                for k in R:
                    extras.extend([evalrow(X[I[j]],Y[k],V,p),evalrow(X[k],Y[I[j]],V,p)])
                for gg,jj,i,k,w in masks:
                    if (gg,jj)==(g,j):extras.append(evalrow(X[i],np.eye(b,dtype=np.int64)[w],V,p))
            if not ok:break
        if not ok:continue
        assert len(extras)==budget
        want=min(W.shape[1],budget)
        actualrank=rank(np.vstack(actual),p) if actual else 0
        extrarank=rank(np.array(extras)@W%p,p) if extras else 0
        if actualrank!=want or extrarank!=want:continue
        print('LOCAL',dict(a=a,b=b,r=r,n=n,ms=ms,bins=bins,p=p,M=M,masks=L,channel_capacity=cap,channels=B,suffix_checks=suffix_checks,budget=budget,delta=W.shape[1],actual=actualrank,attempt=attempt+1),flush=True)
        return suffix_checks
    raise AssertionError(('local witness failed',a,b,r,n,ms,bins,p))

def family(t):return 7,11+44*t,12+68*t,33+187*t

def global_case(a,b,c,r,m,k,p,seed,do_literal=False):
    l=c//(k+1);s=a+b-2;D=a*b-r
    ms=[m]*l+[m+1]*(k*l);G=intervals(ms);assert sum(ms)==r and len(ms)==c
    rng=np.random.default_rng(seed)
    for attempt in range(5):
        X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64);V=makeV(X,Y,p)
        if V.shape[1]!=D:continue
        U=U_of(X,Y,V,p)
        W=[groupW(U,I,D,p) for I in G]
        if [w.shape[1] for w in W]!=[delta(a,b,r,m) for m in ms]:continue
        # Whole-source routing, with distinct point-wise coefficients. Each source has exactly one target.
        # No closed independent cluster: doubles form a directed cycle linking all donor sets.
        target=[(g+1)%l for g in range(l)]+[(g-l)//k for g in range(l,c)]
        received=[[] for _ in range(l)];total_rel=0
        for g,I in enumerate(G):
            P=np.vstack([U[i] for i in I]);L=null(P.T,p).T
            # Literal U may have trivial per-point left relations; compress each U to independent rows first.
            # For the exact surplus count use that compression below.
            from base import rref
            R=[U[i][rref(U[i].T,p)[1],:] for i in I]
            assert all(len(u)==s for u in R)
            P=np.vstack(R);L=null(P.T,p).T;total_rel+=len(L)
            h=target[g];E=(L@np.vstack([(j+1)*u%p for j,u in enumerate(R)])%p)@W[h]%p
            received[h].append(E)
        ranks=[rank(np.vstack(rows),p) for rows in received]
        deficit=sum(w.shape[1] for w in W)
        assert total_rel==deficit
        if sum(ranks)!=deficit:continue
        print('GLOBAL',dict(shape=(a,b,c),r=r,m=m,k=k,p=p,receivers=l,source_groups=c,initial_corank=deficit,projected_rank=sum(ranks),each_receiver=ranks[0],full_complex_rank=a*b*c,attempt=attempt+1),flush=True)
        Z0=np.zeros((r,c),dtype=np.int64);Z1=Z0.copy()
        for g,I in enumerate(G):
            Z0[I,g]=1
            for j,i in enumerate(I):Z1[i,target[g]]=j+1
        np.savez(f'witness_{a}_{b}_{c}_p{p}.npz',X=X,Y=Y,Z0=Z0,Z1=Z1,target=np.array(target),sizes=np.array(ms),p=p)
        if do_literal:
            from base import direct
            for eps in (1,2,3,5,7):
                got=direct(X,Y,(Z0+eps*Z1)%p,p)
                print('LITERAL',dict(shape=(a,b,c),p=p,eps=eps,rank=got,target=a*b*c),flush=True)
                if got==a*b*c:
                    np.savez(f'literal_{a}_{b}_{c}_p{p}.npz',X=X,Y=Y,Z=(Z0+eps*Z1)%p,p=p);break
            else:raise AssertionError('literal rank failed at tested eps')
        return l
    raise AssertionError('global witness failed')

if __name__=='__main__':
    import sys
    if '--global' in sys.argv:
        T=0
        for p in (1009,1013):
            T+=global_case(*family(1),2,3,p,2026120300+p)
            T+=global_case(4,10,12,20,1,2,p,2026120310+p,True)
            T+=global_case(5,21,32,60,1,7,p,2026120320+p)
            T+=global_case(7,16,21,56,2,2,p,2026120330+p,False)
        print('GLOBAL_SUMMARY',T,flush=True)
    else:
        cases=[(7,55,220,2,[2,3,3,3],[[0],[0,1],[0,1],[0,1]]),
               (7,55,220,2,[3,3,3],[[0],[1],[0,1]]),
               (7,99,407,2,[2,3,3,3],[[0],[0,1],[0,1],[0,1]]),
               (9,20,85,2,[3,3],[[0,1],[0]]),
               (10,27,142,2,[4,4],[[0,2],[0,1]]),
               (5,21,60,1,[2]*7,[[0]]*7)]
        # Select only legal local tests; ensure tests include masks that share columns.
        legal=[]
        for a,b,r,n,ms,Js in cases:
            M=n+sum(ms);es=[ell(a,b,r,m) for m in ms];cap=min(a-max(ms),(a-n)//2)
            if a*b-r>=a+b-2 and delta(a,b,r,n)>0 and a-n>=max(ms) and M<=min(b,r) and sum(es)<=min(r-M,cap*(b-M)) and max(es)<=b-M:
                legal.append((a,b,r,n,ms,Js))
        # Find deterministic additional legal cases with shared channels and nontrivial partial bins.
        for a,b,ms in [(8,25,[3,3,3]),(9,30,[3,4]),(10,35,[4,4,4])]:
            n=2;M=n+sum(ms);B=b-M;cap=min(a-max(ms),(a-n)//2)
            for r in range(M,a*b-a-b+3):
                es=[ell(a,b,r,m) for m in ms]
                if delta(a,b,r,n)>0 and B<sum(es)<=min(cap*B,r-M) and max(es)<=B:
                    legal.append((a,b,r,n,ms,[list(range(0,m-1,2)) for m in ms]));break
        total=0
        for p in (1009,1013):
            for z,case in enumerate(legal):total+=local(*case,p,2026120300+p+z*100)
        print('LOCAL_SUMMARY',len(legal)*2,'suffix_checks',total,flush=True)
