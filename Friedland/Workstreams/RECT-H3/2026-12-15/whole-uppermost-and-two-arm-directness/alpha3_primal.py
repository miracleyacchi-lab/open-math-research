"""Genuine pair/Gale certificates over GF(1009); no dimensions extrapolated."""
import hashlib
import json
import numpy as np
P=1009
CASES=[[5,5,7,3,910389],[5,6,8,3,910406],[5,6,9,3,910423],[6,6,11,3,910440],[7,8,18,3,910457]]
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
expected=[]
for a in range(5,8):
    for b in range(a,2*a-1):
        L=a+b-2
        v=L//3
        if (v>=3 and 2*v+1<=b) or (a>=6 and L%3==0):
            continue
        for c in range(b+1,(a-1)*(b-1)):
            if (a*b*c+L+c-1)//(L+c)==a*b-(2*L-3):
                expected.append([a,b,c])
assert [xyz[:3] for xyz in CASES]==expected
print("Exhaustive small deficit-layer exceptions:",expected)
for a,b,c,A,seed in CASES:
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    R=np.random.default_rng(seed)
    x=R.integers(1,P,size=(r,a))
    y=R.integers(1,P,size=(r,b))
    z=np.concatenate((-R.integers(1,P,size=(r-c,c)),np.eye(c,dtype=np.int64)),axis=0)%P
    U,V,W=np.eye(a,dtype=np.int64),np.eye(b,dtype=np.int64),np.eye(c,dtype=np.int64)
    M=[]
    for i in range(r):
        u=np.einsum("ad,b,c->abcd",U,y[i],z[i]).reshape((a*b*c,a))
        v=np.einsum("a,bd,c->abcd",x[i],V,z[i]).reshape((a*b*c,b))
        w=np.einsum("a,b,cd->abcd",x[i],y[i],W).reshape((a*b*c,c))
        M.extend([u,v,w])
    Q=np.concatenate(M,axis=1)%P
    _,pvt=echelon(Q.T)
    assert len(pvt)==a*b*c
    print(a,b,c,r,len(pvt),hashlib.sha256(Q.astype("<u2",copy=False).tobytes()).hexdigest())
print("PASS: all five needed short-dimension E=2L-3 primal tangent ranks.")
