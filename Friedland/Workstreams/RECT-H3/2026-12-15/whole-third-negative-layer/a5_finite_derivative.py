"""Genuine pair/Gale certificates over GF(1009); no dimensions extrapolated."""
import hashlib
import json
import numpy as np
P=1009

CASES=[]
for b in range(5,65):
    a=5; L=b+3; E=2*L+3; r=5*b-E
    c0=max(b+1,1+((r-1)*L)//(E+1))
    c1=min(4*(b-1)-1,r*L//E)
    for c in range(c0,c1+1):
        J=r-2*c
        assert J>0
        if b>=14 and 3*((c-1)//J)<=b-1:continue
        CASES.append((a,b,c))
assert CASES==[(5,18,21),(5,45,61),(5,51,70),(5,53,73),(5,57,79),(5,59,82),(5,61,85),(5,63,88)]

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
    assert E==2*L+3
    J=r-2*c
    n=c-J
    random=np.random.default_rng(seed)
    x=random.integers(1,P,size=(r,a))
    y=random.integers(1,P,size=(r,b))
    W=null((x[:,:,None]*y[:,None,:]).reshape(r,a*b))
    if W.shape[1]!=E:return None
    W=W.reshape(a,b,E)
    h,rem=divmod(n,J)
    cap=(L-3)//3
    if h+bool(rem)<=cap:
        siz=[h+(i<rem) for i in range(J)]
        shared=0
    else:
        h=cap
        siz=[h]*J
        shared=n-J*h
    bins=[]
    first=0
    for k in siz:
        bins.append(list(range(first,first+k)))
        first+=k
    pred=[None]*n
    for group in bins:
        for p,q in zip(group,group[1:]+group[:1]):
            pred[q]=p
    if shared==1:
        s=n-1
        outside=bins[-1]
        a0,a1=outside[:2]
        pred[s]=a0
        pred[a1]=s
        for group in bins[:(3 if L%3==1 else 2)]:group.append(s)
    elif shared==2:
        assert J>=3 and L%3==2
        s,t=n-2,n-1
        pred[s]=t;pred[t]=s
        bins[0].append(s)
        bins[1].append(t)
        bins[2].extend([s,t])
    else: assert shared==0
    assert all(isinstance(p,int) for p in pred)
    jets=[np.concatenate((np.einsum("u,uve->ve",x[i],W),np.einsum("v,uve->ue",y[i],W)))%P for i in range(r)]
    nvar=3*n
    K=[]
    for j in range(n):
        pp,qq=2*pred[j],2*pred[j]+1
        R=np.vstack((jets[2*j],jets[2*j+1],np.einsum("u,v,uve->e",x[pp],y[qq],W),np.einsum("u,v,uve->e",x[qq],y[pp],W)))%P
        u=null(R)
        if u.shape[1]!=3:return None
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
            M[:,3*j:3*j+3]=((wt[0]*(Q[:,:z]@jets[marks[0]])+wt[1]*(Q[:,z:2*z]@jets[marks[1]]))@K[j])%P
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
