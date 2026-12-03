"""Search strict additive-score partitions. Only exact integer verification is a certificate."""
import sys, math, json
from pathlib import Path
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog
from matroid_partition import incidence, rank

def certify(E,M,G,r,fmt):
    D,N=M.shape;a,b,c=fmt;n=a+b+c
    # use full part incidences; M with dropped rows suffices, but full variables aid numerical LP.
    full=np.zeros((n,N),np.int64)
    for j,(x,y,z) in enumerate(E):full[[x,a+y,a+b+z],j]=1
    owner=np.empty(N,int)
    for t,ls in enumerate(G):owner[ls]=t
    # strict margin >= 1 for score of owner vs all alternatives
    A=np.zeros((N*(r-1),r*n),np.int64);v=0
    for e in range(N):
        for t in range(r):
            q=owner[e]
            if q==t:continue
            A[v,t*n:(t+1)*n]=full[:,e];A[v,q*n:(q+1)*n]=-full[:,e];v+=1
    lp=linprog(np.zeros(r*n),A_ub=A,b_ub=-np.ones(v),bounds=[(None,None)]*(r*n),method='highs')
    if not lp.success:return None
    for scale in (100,1000,10000):
        W=np.round(lp.x*scale).astype(np.int64)
        if np.all(A@W<0):
            assert all(rank(M[:,g],1009)==len(g) for g in G)
            return W.reshape(r,n).tolist()
    return None

def search(fmt,tries=400):
    E,M=incidence(*fmt);D,N=M.shape;r=(N+D-1)//D;rng=np.random.default_rng(20261202+N)
    owners=np.repeat(np.arange(r),D);best=0
    for it in range(tries):
        # Capacity-constrained assignment by linear additive score.
        W=rng.normal(size=(r,D));cost=W@M
        row,col=linear_sum_assignment(-cost[owners,:]);G=[[] for _ in range(r)]
        for k,j in zip(row,col):G[owners[k]].append(int(j))
        rk=sum(rank(M[:,g],1009) for g in G);best=max(best,rk)
        if rk==N:
            ww=certify(E,M,G,r,fmt)
            if ww is not None:return {'format':fmt,'r':r,'groups':G,'weights':ww,'attempt':it+1},best
    return None,best
if __name__=='__main__':
    out=[]
    for fmt in [(2,2,2),(3,3,3),(4,4,4),(4,4,6),(4,5,6),(5,5,5),(6,6,6)]:
        z,best=search(fmt);print('COHERENT',fmt,'best_sum_rank',best,'success',z is not None,'attempt',z['attempt'] if z else None,flush=True)
        if z:out.append(z)
    Path(__file__).with_name('coherent_certificates.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
