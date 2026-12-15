"""Exact exhaustion and genuine actual pair/Gale witness of third negative at a>=7."""
def cover_cases():
    left=[]
    for a in range(7,14):
        n=a-2
        B=((3*n-1)//2)*(2*n+3)+6*n+9
        for b in range(a,B+1):
            L=a+b-2
            E=2*L+3
            r=a*b-E
            c0=max(b+1,((r-1)*L)//(E+1)+1)
            c1=min((a-1)*(b-1)-1,r*L//E)
            for c in range(c0,c1+1):
                J=r-2*c
                P=c-J
                k=(P+J-1)//J
                sig=J*L-3*c
                v=L%3
                assert (a*b*c+L+c-1)//(L+c)==r and J>0 and 0<=sig<L+c
                if b>=8 and L>=14 and P>=2*J and c<=J*(L//3) and (a-3)*(b-3)>=2*k+3 and (a-2)*(b-5)>=2*k:continue
                h=(L-3-v)//3
                if v and sig<J*v and b>=9 and L>=20 and h>=5 and (a-3)*(b-3)>=4*(h+1)+5 and P>=(6*h+8 if v==1 else 4*h+10):continue
                left.append([a,b,c,-3])
    assert left==[[7,8,12,-3],[7,18,36,-3],[7,20,41,-3],[8,14,32,-3],[9,9,21,-3],[9,12,31,-3]]
    return left
"""Genuine pair/Gale certificates over GF(1009); no dimensions extrapolated."""
import hashlib
import json
import numpy as np
P=1009
CASES=cover_cases()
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
    assert E==2*L-A and A==-3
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
