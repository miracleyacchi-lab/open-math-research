"""Exact projected first derivative certificates, using actual pair kernels.
No claim of building the much larger literal tensor Jacobian.
"""
from verify import rank,null,edges
import numpy as np
from numba import njit

@njit
def _rank(M,p,inv):
    M=M.copy()%p;h=0
    for j in range(M.shape[1]):
        if h==M.shape[0]:break
        ix=h
        while ix<M.shape[0] and M[ix,j]==0:ix+=1
        if ix==M.shape[0]:continue
        if ix!=h:
            for k in range(j,M.shape[1]):
                t=M[h,k];M[h,k]=M[ix,k];M[ix,k]=t
        t=inv[M[h,j]]
        for k in range(j,M.shape[1]):M[h,k]=(M[h,k]*t)%p
        for i in range(h+1,M.shape[0]):
            t=M[i,j]
            if t!=0:
                M[i,j]=0
                for k in range(j+1,M.shape[1]):M[i,k]=(M[i,k]-t*M[h,k])%p
        h+=1
    return h

def fast_rank(A,p):return _rank(np.asarray(A,dtype=np.int64),p,np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64))

def go(a,b,c,r,m,v,L,full_pure,cross_cluster,p,seed):
    assert c==L*(v+1) and r==L*(m+v*(m+1)) and r*(a+b+c-2)==a*b*c
    G=[];clusters=[];start=0
    for q in range(L):
        ids=[]
        for n in [m]+[m+1]*v:
            ids.append(len(G));G.append(list(range(start,start+n)));start+=n
        clusters.append(ids)
    assert start==r
    routes={}
    for q,grp in enumerate(clusters):
        h=(q-1)%L;hp=(q-2)%L if cross_cluster else h
        for j,g in enumerate(grp):
            for i,k in enumerate(G[g]):
                if 1<=j<=full_pure:targets=[clusters[h][0]]
                elif j==full_pure+1 and i==0:targets=[clusters[hp][0]]
                else:targets=clusters[h]
                routes[k]=(i,tuple(targets))
    Wdims=[(a-len(g))*(b-len(g))-(r-len(g)) for g in G]
    assert min(Wdims)>0 and sum(Wdims)==sum(len(g)*(len(g)-1) for g in G)
    allrows=[];cluster_rows=[[] for _ in range(L)]
    for g in G:
        for i,j in edges(g):
            route=routes[i] if routes[i][0]<routes[j][0] else routes[j]
            q=route[1][0]//(v+1)
            k=len(allrows);allrows.append((i,j,route[1]));cluster_rows[q].append(k)
    for q,rows in enumerate(cluster_rows):
        target=clusters[q];labels=set(i for g in target for i in G[g]);pure=[allrows[k] for k in rows if len(allrows[k][2])==1];mixed=[allrows[k] for k in rows if len(allrows[k][2])>1]
        sources={i for k in rows for i in allrows[k][:2]};assert not labels&sources
        N=len(labels|sources);K=len(mixed);ds=[Wdims[g]-(len(pure) if g==target[0] else 0) for g in target]
        assert min(ds)>0 and K==sum(ds) and N<=b and N<=r and K<=b-1 and max(d+n for d,n in zip(ds,[m]+[m+1]*v))<=b-1
        assert 2*(m+1)<=a-2 and len(rows)==sum(Wdims[g] for g in target)
    rng=np.random.default_rng(seed)
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    assert fast_rank(np.einsum('ia,ib->iab',X,Y).reshape(r,-1),p)==r
    W=[]
    for g,d in zip(G,Wdims):
        A=null(X[g],p);B=null(Y[g],p);assert A.shape[1]==a-len(g) and B.shape[1]==b-len(g)
        Xq=X@A%p;Yq=Y@B%p
        T=np.einsum('ia,ib->iab',Xq,Yq).reshape(r,-1)
        V=null(T,p);assert V.shape[1]==d
        W.append(np.column_stack([(A@V[:,j].reshape(A.shape[1],B.shape[1])@B.T%p).ravel() for j in range(d)]))
    rowmat=np.array([np.outer(X[i],Y[j]).ravel() for i,j,_ in allrows],dtype=np.int64)
    off=np.cumsum([0]+Wdims);D=off[-1];assert D==len(allrows)
    leading=[];pure_ranks=[];mixed_ranks=[]
    for q,rows in enumerate(cluster_rows):
        target=clusters[q];vals=[]
        for h in target:
            E=rowmat[rows]@W[h]%p
            for z,k in enumerate(rows):
                if h not in allrows[k][2]:E[z]=0
            vals.append(E)
        A=np.hstack(vals);s=fast_rank(A,p);assert s==A.shape[1]
        leading.append(s)
        pure_rows=[z for z,k in enumerate(rows) if len(allrows[k][2])==1];mixed_rows=[z for z,k in enumerate(rows) if len(allrows[k][2])>1]
        P=A[pure_rows,:Wdims[target[0]]];assert fast_rank(P,p)==len(pure_rows)
        M=A[mixed_rows];Q=np.hstack([M[:,:Wdims[target[0]]]@null(P,p)%p,M[:,Wdims[target[0]]:]])
        assert fast_rank(Q,p)==len(mixed_rows);pure_ranks.append(len(pure_rows));mixed_ranks.append(len(mixed_rows))
    literal=[]
    for tau in (2,3,4):
        A=np.zeros((D,D),dtype=np.int64)
        for k,(i,j,_) in enumerate(allrows):
            t1,tg1=routes[i];t2,tg2=routes[j]
            for h in set(tg1)|set(tg2):
                coef=((pow(tau,t1,p) if h in tg1 else 0)-(pow(tau,t2,p) if h in tg2 else 0))%p
                if coef:A[k,off[h]:off[h+1]]=coef*(rowmat[k]@W[h]%p)%p
        rr=fast_rank(A,p);literal.append((tau,rr))
        if rr==D:break
    assert literal[-1][1]==D
    print('GLOBAL',dict(shape=(a,b,c),r=r,p=p,clusters=L,cross_cluster=cross_cluster,N=N,pure_rank=pure_ranks[0],mixed_rank=mixed_ranks[0],all_leading_ranks=leading,initial_corank=int(D),initial_rank=int(a*b*c-D),literal_gauge=literal,full_rank=a*b*c),flush=True)

if __name__=='__main__':
    import sys
    count=0
    for i,sh in enumerate([(10,46,66,253,3,5,11,3,False),(12,60,80,384,4,4,16,2,True)]):
        for p in (1009,1013):
            if i==1 and p==1013 and '--large-recheck' not in sys.argv:continue
            go(*sh,p,20261203+100*i+p);count+=1
    print('ALL_SELECTED_GLOBAL_PROJECTED_CERTIFICATES_PASSED',count,flush=True)
