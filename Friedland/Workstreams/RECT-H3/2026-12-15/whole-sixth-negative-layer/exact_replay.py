"""Genuine pair/Gale certificates over GF(1009); no dimensions extrapolated."""
import hashlib
import json
import numpy as np
P=1009


CASES=[]
Y=6
for b in range(5,85):
    a=5; L=b+3; E=2*L+Y; r=5*b-E
    c0=max(b+1,((r-1)*L)//(E+1)+1)
    c=min(4*(b-1)-1,r*L//E)
    if c<c0:continue
    J=r-2*c;Pairs=c-J;k=(Pairs+J-1)//J
    if b>=23 and Pairs>=2*J and 2*(b-3)>=2*k+3 and 3*(b-5)>=2*k and Y*k<=min(b-1,L-Y):continue
    CASES.append((5,b,c))
print("a5 complement",len(CASES),CASES,flush=True)
for a in range(6,16):
    for b in range(a,32-a):
        L=a+b-2; E=2*L+Y; r=a*b-E
        c0=max(b+1,((r-1)*L)//(E+1)+1)
        c=min((a-1)*(b-1)-1,r*L//E)
        if c<c0: continue
        CASES.append((a,b,c))
print("total",len(CASES),CASES,flush=True)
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
def check(a,b,c,seed):
    L=a+b-2
    r=(a*b*c+L+c-1)//(L+c)
    E=a*b-r
    Y=6
    assert E==2*L+Y
    J=r-2*c
    n=c-J
    random=np.random.default_rng(seed)
    x=random.integers(1,P,size=(r,a))
    y=random.integers(1,P,size=(r,b))
    W=null((x[:,:,None]*y[:,None,:]).reshape(r,a*b))
    if W.shape[1]!=E:return None
    W=W.reshape(a,b,E)
    u,v=divmod(L,Y)
    h=u-1
    shared=n-J*h
    if shared<=0:
        d,left=divmod(n,J)
        bins=[]
        first=0
        for j in range(J):
            width=d+(j<left)
            bins.append(list(range(first,first+width)))
            first+=width
    else:
        assert J*v>=Y*shared
        bins=[list(range(j*h,(j+1)*h)) for j in range(J)]
        spill=list(range(J*h,n))
        for q in range(Y*shared):
            t=spill[q//Y]
            dst=q//v
            if t not in bins[dst]:bins[dst].append(t)
    pred=[(j-1)%n for j in range(n)]
    assert all(isinstance(p,int) for p in pred)
    jets=[np.concatenate((np.einsum("u,uve->ve",x[i],W),np.einsum("v,uve->ue",y[i],W)))%P for i in range(r)]
    nvar=Y*n
    K=[]
    for j in range(n):
        pp,qq=2*pred[j],2*pred[j]+1
        R=np.vstack((jets[2*j],jets[2*j+1],np.einsum("u,v,uve->e",x[pp],y[qq],W),np.einsum("u,v,uve->e",x[qq],y[pp],W)))%P
        u=null(R)
        if u.shape[1]!=Y:return None
        K.append(u)
    rows=[]
    z=a+b
    for k,bin in enumerate(bins):
        marks=[2*n+3*k+t for t in range(3)]
        G=np.concatenate([jets[i] for i in marks],axis=0)
        Q=null(G.T).T
        if Q.shape[0]!=3*z-E:return None
        M=np.zeros((Q.shape[0],nvar),dtype=np.int64)
        for j in bin:
            wt=random.integers(1,P,size=2)
            M[:,Y*j:Y*(j+1)]=((wt[0]*(Q[:,:z]@jets[marks[0]])+wt[1]*(Q[:,z:2*z]@jets[marks[1]]))@K[j])%P
        rows.append(M)
    H=np.concatenate(rows,axis=0)
    q=H.shape[1]
    _,pvt=echelon(H)
    if len(pvt)!=q:return None
    return [a,b,c,r,J,n,E,seed,*H.shape,len(pvt),hashlib.sha256(H.astype("<u2",copy=False).tobytes()).hexdigest()]
for a,b,c in CASES:
    for seed in range(91810,91840):
        res=check(a,b,c,seed)
        if res is not None:print(json.dumps(res),flush=True);break
    else:raise RuntimeError((a,b,c))
print("PASS: exact source extension and recipient conormal reductions on actual tangent arms.")
