"""Literal integer modular elimination. No floating arithmetic."""
import numpy as np
from random import Random
from verify import uniform_cases

def rankp(a,p,q,s,R,C,seed,P=1009,reverse=False):
    rng=Random(seed)
    def v(d):return np.array([rng.randrange(1,1009) for _ in range(d)],dtype=np.int64)
    A,B,D=(np.eye(d,dtype=np.int64) for d in (a,p,q));out=[]
    def put(x,y,z):out.append((x[:,None,None]*y[None,:,None]*z[None,None,:]).ravel()%P)
    for _ in range(s):
        x,y,z=v(a),v(p),v(q)
        for e in A:put(e,y,z)
        for e in D:put(x,y,e)
        for e in B:put(x,e,z)
    for _ in range(R):
        x,y=v(a),v(p)
        for e in D:put(x,y,e)
    for _ in range(C):
        x,z=v(a),v(q)
        for e in B:put(x,e,z)
    M=np.array(out,dtype=np.int64)
    if reverse:M=M.T[::-1,::-1].copy()
    rank=0
    for j in range(M.shape[1]):
        vj=np.flatnonzero(M[rank:,j])
        if not vj.size:continue
        k=rank+int(vj[0]);M[[rank,k]]=M[[k,rank]]
        M[rank,j:]=M[rank,j:]*pow(int(M[rank,j]),-1,P)%P
        M[rank+1:,j:]=(M[rank+1:,j:]-M[rank+1:,j,None]*M[rank,None,j:])%P
        rank+=1
        if rank==M.shape[0]:break
    return rank

if __name__=='__main__':
    for B,C,a,p,q,s,R,K in uniform_cases(7,25,5,5):
        target=a*p*q
        rr=rankp(a,p,q,s,R,K,0)
        ri=rankp(a,p,q,s,R,K,0,P=1013,reverse=True)
        assert rr==ri==target
        print(B,C,a,p,q,s,R,K,rr,ri,target,flush=True)
