"""Genuine pair/Gale certificates over GF(1009); no dimensions extrapolated."""
import hashlib
import json
import numpy as np
P=1009
CASES=[[6,6,12,4],[6,7,14,4],[6,9,18,4],[6,10,20,4],[6,10,21,4],[6,11,22,4],[6,11,23,4],[7,8,19,4],[7,8,20,4],[7,9,22,4],[7,10,24,4],[7,10,25,4],[7,7,18,5],[7,8,21,5],[7,9,23,5],[7,9,24,5],[7,11,29,5],[7,12,31,5],[7,12,32,5],[7,13,34,5],[7,16,41,5],[7,16,42,5],[5,5,7,3],[5,6,8,3],[5,6,9,3],[6,6,11,3],[7,8,18,3],[8,8,21,3],[8,10,27,3],[8,10,28,3],[9,9,28,3],[9,10,31,3],[9,10,32,3],[9,12,39,3],[10,11,40,3],[10,12,44,3],[10,14,52,3],[10,14,53,3]]
def echelon(M):
    M=M.copy()%P
    pvt=[]
    row=0
    for col in range(M.shape[1]):
        cand=np.flatnonzero(M[row:,col])
        if not len(cand):
            continue
        p=row+int(cand[0])
        if p!=row:
            M[[p,row],col:]=M[[row,p],col:]
        M[row,col:]=M[row,col:]*pow(int(M[row,col]),-1,P)%P
        M[row+1:,col:]=(M[row+1:,col:]-M[row+1:,col,None]*M[row,col:])%P
        pvt.append(col)
        row+=1
        if row==M.shape[0]:
            break
    return M,pvt
def null(M):
    row,pvt=echelon(M)
    fr=[x for x in range(M.shape[1]) if x not in set(pvt)]
    N=np.zeros((M.shape[1],len(fr)),dtype=np.int64)
    N[fr,np.arange(len(fr))]=1
    for j,p in reversed(list(enumerate(pvt))):
        N[p]=-(row[j,p+1:]@N[p+1:])%P
    assert not np.any((M@N)%P)
    return N
def verify(a,b,c,A,seed):
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    E=a*b-r
    assert E==2*L-A
    dim=E-L
    n=r-c
    R=np.random.default_rng(seed)
    x=R.integers(1,P,size=(r,a))
    y=R.integers(1,P,size=(r,b))
    C=np.concatenate((np.eye(n,dtype=np.int64),R.integers(1,P,size=(n,c))),axis=1)
    W=null((x[:,:,None]*y[:,None,:]).reshape((r,a*b)))
    if W.shape!=(a*b,E):
        return None
    W=W.reshape((a,b,E))
    K=[]
    for j in range(r):
        D=np.concatenate((np.einsum("k,kve->ve",x[j],W),np.einsum("v,kve->ke",y[j],W)),axis=0)
        Kj=null(D%P)
        if Kj.shape!=(E,dim):
            return None
        K.append(Kj)
    M=np.concatenate([np.kron(C[:,j:j+1],K[j]) for j in range(r)],axis=1)%P
    _,pvt=echelon(M)
    if len(pvt)!=r*dim:
        return None
    digest=hashlib.sha256(M.astype("<u2",copy=False).tobytes()).hexdigest()
    return [int(v) for v in [a,b,c,A,seed,a*b*c,r,E,dim,*M.shape,len(pvt)]]+[digest]
out=[]
for j,(a,b,c,A) in enumerate(CASES):
    for t in range(12):
        result=verify(a,b,c,A,910015+17*j+t)
        if result is not None:
            out.append(result)
            print(json.dumps(result),flush=True)
            break
    else:
        raise RuntimeError((a,b,c,A))
print("PASS formats",len(out),"sum tangent ranks",sum(x[5] for x in out),"sum normal ranks",sum(x[11] for x in out))
