"""Exact modular verification of high-density mixed slice row jets.
Requires numpy and networkx; no floating-point rank calculations.
"""
import sys
import numpy as np
import networkx as nx
from math import ceil
from itertools import product


def row_data(u,v,L,s,D):
    assert 3<=s and 2*s<=L<=u<=v
    j=(L+s-1)//s
    q,b=divmod(D-(u-L)*j,L)
    h=[q+int(i<b) for i in range(L)]+[j]*(u-L)
    supply=[v-1-h[i] for i in range(L)]
    demand=[(s-1)*h[i]-(L-1) if i<L else s*h[i]-L for i in range(u)]
    assert sum(h)==D and min(h)>=1 and min(supply)>=0 and min(demand)>=0
    assert sum(supply)-sum(demand)==L*(u+v-2)-s*D
    return h,supply,demand


def routing(u,v,L,s,D):
    h,supply,demand=row_data(u,v,L,s,D)
    graph=nx.DiGraph()
    for i in range(L):
        graph.add_edge('start',('src',i),capacity=supply[i])
        for j in range(u):
            if i!=j:
                graph.add_edge(('src',i),('dst',j),capacity=h[j]-1)
    for j in range(u):
        graph.add_edge(('dst',j),'end',capacity=demand[j])
    val,flow=nx.maximum_flow(graph,'start','end')
    assert val==sum(demand),(u,v,L,s,D,val,sum(demand))
    assign=[]
    for i in range(L):
        a=[]
        for j in range(u):
            if i!=j:a.extend([j]*flow[('src',i)].get(('dst',j),0))
        a.extend([-1]*(supply[i]-len(a)))
        assign.append(a)
    return h,supply,demand,assign


def rref(A,p):
    A=np.asarray(A,dtype=np.int64).copy()%p
    m,n=A.shape
    piv=[]
    for j in range(n):
        i=len(piv)
        if i==m:break
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+int(nz[0]);A[[i,k]]=A[[k,i]]
        A[i]=(A[i]*pow(int(A[i,j]),-1,p))%p
        w=A[:,j].copy();w[i]=0
        A=(A-w[:,None]*A[i])%p
        piv.append(j)
    return A,piv


def rank(A,p):
    A=np.asarray(A,dtype=np.int64).copy()%p
    m,n=A.shape;i=0
    for j in range(n):
        if i==m:break
        nz=np.flatnonzero(A[i:,j])
        if not len(nz):continue
        k=i+int(nz[0]);A[[i,k]]=A[[k,i]]
        A[i,j:]=(A[i,j:]*pow(int(A[i,j]),-1,p))%p
        w=A[i+1:,j].copy()
        A[i+1:,j:]=(A[i+1:,j:]-w[:,None]*A[i,j:])%p
        i+=1
    return i


def nullspace(A,p):
    R,piv=rref(A,p);n=A.shape[1]
    f=[i for i in range(n) if i not in set(piv)]
    K=np.zeros((n,len(f)),np.int64)
    for i,j in enumerate(f):K[j,i]=1
    if piv and f:K[piv,:]=-R[:len(piv),:][:,f]%p
    return K


def local(u,v,L,s,p,rng):
    D=L*(u+v-2)//s
    h,supply,demand,assign=routing(u,v,L,s,D)
    Z=np.array([[pow(i+1,j,p) for j in range(s)] for i in range(L)],np.int64)
    cells=[];dim=0
    for i,j in product(range(u),range(v)):
        if i==j and i<L:continue
        idx=sorted(set(k for k in [i,j] if k<L))
        K=nullspace(Z[idx,:],p)
        cells.append((i,j,dim,K));dim+=K.shape[1]
    assert dim==s*(u*v-L)-L*(u+v-2)
    probes=[]
    for i in range(u):
        num=supply[i] if i<L else v-h[i]
        for k in range(num):
            y=rng.integers(0,p,size=v,dtype=np.int64)
            if i<L:y[i]=0
            target=assign[i][k] if i<L else -1
            probes.append((i,target,y))
    assert len(probes)==u*v-D-L
    M0=np.zeros((len(probes)*s,dim),np.int64);M1=M0.copy()
    for k,(src,dst,y) in enumerate(probes):
        for i,j,c,K in cells:
            if i==src:M0[k*s:(k+1)*s,c:c+K.shape[1]]=y[j]*K%p
            if i==dst:M1[k*s:(k+1)*s,c:c+K.shape[1]]=y[j]*K%p
    ker=nullspace(M0,p);coker=nullspace(M0.T,p)
    if ker.shape[1]!=sum(demand) or coker.shape[1]!=sum(supply):return None
    jet=(coker.T@M1@ker)%p
    if rank(jet,p)!=ker.shape[1]:return None
    eps=next((e for e in range(1,5) if rank((M0+e*M1)%p,p)==dim),None)
    if eps is None:return None
    return dim,ker.shape[1],coker.shape[1],eps


def tangent(u,v,n,r,p,rng):
    A=np.zeros((u*v*n,r*(u+v+n)),np.int64)
    for h in range(r):
        x,y,z=[rng.integers(0,p,size=d,dtype=np.int64) for d in (u,v,n)]
        for i in range(u):
            A[i*v*n:(i+1)*v*n,h*(u+v+n)+i]=(y[:,None]*z).ravel()%p
        for j in range(v):
            A[np.arange(u)[:,None]*v*n+j*n+np.arange(n),h*(u+v+n)+u+j]=x[:,None]*z%p
        for k in range(n):
            A[np.arange(u*v)*n+k,h*(u+v+n)+u+v+k]=(x[:,None]*y).ravel()%p
    return rank(A,p)


def main():
    shapes=[(6,6,6,3),(7,7,7,3),(7,10,7,3),(8,8,6,3),(10,11,6,3),
            (12,12,9,3),(8,8,8,4),(9,10,9,4),(10,13,8,4),(12,12,10,5)]
    for p in ([int(sys.argv[1])] if len(sys.argv)>1 else (1009,1013)):
        rng=np.random.default_rng(p+20261206)
        for u,v,L,s in shapes:
            for trial in range(1,11):
                result=local(u,v,L,s,p,rng)
                if result is not None:break
            assert result is not None,(u,v,L,s,p)
            print('local',p,(u,v,L,s),'(columns,kernel0,coker0,epsilon)=',result,'attempt',trial,flush=True)
        for u,v,n in [(7,7,9)]:
            # Literal original Jacobians at expected rank; only selected cases with
            # a valid high-density exact partition are asserted in arithmetic.py.
            r=(u*v*n+u+v+n-3)//(u+v+n-2)
            R=tangent(u,v,n,r,p,rng)
            assert R==u*v*n,(p,u,v,n,r,R)
            print('literal',p,(u,v,n),r,R,flush=True)
    print('PASS',flush=True)

if __name__=='__main__':main()
