#!/usr/bin/env python3
"""Independent audit of the maximal distinct-group systems in LOWER34."""
import hashlib,json,sys
from pathlib import Path
import numpy as np
P=1009
rng=np.random.default_rng(202612170923)
def null(A,n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n).copy()%P
    piv=[]; h=0
    for j in range(n):
        ids=np.flatnonzero(A[h:,j])
        if not len(ids):continue
        i=h+int(ids[0]); A[[i,h]]=A[[h,i]]
        A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
        ids=np.flatnonzero(A[:,j]);ids=ids[ids!=h]
        A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[h,j:])%P
        piv.append(j);h+=1
        if h==len(A):break
    free=[j for j in range(n) if j not in piv]
    K=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        K[i,j]=1; K[i,piv]=-A[:h,j]%P
    return K
def products(p,n,H,s,offset):
    N=p*n-H-s
    X=rng.integers(0,P,(N,p),dtype=np.int64)
    Y=rng.integers(0,P,(N,n),dtype=np.int64)
    R=(X[:,:,None]*Y[:,None,:]).reshape(N,p*n)
    marks=np.zeros((s,p*n),dtype=np.int64)
    for i in range(s):marks[i,(offset+i)*n+i]=1
    return X,Y,R,np.vstack((R,marks))
def full_rank(rows,width):
    """Forward exact elimination (int64, residues always bounded)."""
    A=np.asarray(rows,dtype=np.int64).reshape(-1,width).copy()%P
    h=0
    for j in range(width):
        ids=np.flatnonzero(A[h:,j])
        if len(ids)==0:continue
        i=h+int(ids[0]); A[[i,h]]=A[[h,i]]
        A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
        ids=np.flatnonzero(A[h+1:,j])+h+1
        if len(ids):
            A[ids,j:]=(A[ids,j:]-A[ids,j,None]*A[h,j:])%P
        h+=1
        if h==len(A):break
    return h
def test(v):
    p,k,n,H,s,m,G,t,same=v
    assert same==0 and s+t<=k<=p
    X,Y,R,Rm=products(p,n,H,s,0)
    U,V,D,Dm=products(p,m,G,t,s)
    assert len(null(Rm,p*n))==H
    F=null(Dm,p*m);assert len(F)==G
    N=len(X)
    E=[i*n+u for i in range(k,p) for u in range(s,n)]
    J=null(R[:,E].T,N)
    d=N-len(E);assert len(J)==d
    # Use the smaller of the two exact charts, never omit a condition.
    z=max(0,G-m)
    rows=[]
    F3=F.reshape(G,p,m)
    priv=[]
    for i in range(k):
        for u in range(s,n):priv.append((i,u,i))
    for u in range(s):
        for i in range(k,p):priv.append((i,u,u))
    if d*G<=N*z:
        width=d*G; chart='J-first'
        for h,x in enumerate(X):
            evals=np.einsum("i,gij->gj",x,F3)%P
            for e in evals.T:rows.append(np.outer(J[:,h],e).reshape(-1)%P)
        for i,u,vv in priv:
            w=J@(X[:,i]*Y[:,u]%P)%P
            for e in F3[:,vv,:].T:rows.append(np.outer(w,e).reshape(-1)%P)
            if s<=vv<s+t:
                for e in F3[:,:,vv-s].T:rows.append(np.outer(w,e).reshape(-1)%P)
    else:
        width=N*z;chart='tangent-first'
        K=[]
        for x in X:
            evals=np.einsum("i,gij->jg",x,F3)%P
            Z=null(evals,G)
            assert len(Z)==z
            K.append(Z)
        K=np.stack(K);W=(K@F%P).reshape(N,z,p,m)
        for i in range(k,p):
            for u in range(s,n):
                weights=X[:,i]*Y[:,u]%P
                for e in K.transpose(2,0,1):rows.append((weights[:,None]*e).reshape(-1)%P)
        for i,u,vv in priv:
            weights=X[:,i]*Y[:,u]%P
            for e in W[:,:,vv,:].transpose(2,0,1):rows.append((weights[:,None]*e).reshape(-1)%P)
            if s<=vv<s+t:
                for e in W[:,:,:,vv-s].transpose(2,0,1):rows.append((weights[:,None]*e).reshape(-1)%P)
    rank=full_rank(rows,width) if width else 0
    assert rank==width,(v,rank,width)
    return dict(case=v,N=N,d=d,z=z,columns=width,rows=len(rows),rank=rank,chart=chart)

def main():
    doc=json.loads(Path(sys.argv[1]).read_text())
    cov=doc["cover"];assert doc["all"]==2343 and len(cov)==561
    reps=sorted({tuple(x["w"]) for x in cov});assert len(reps)==doc["frontier"]==324
    for x in cov:
        v,w=x["v"],x["w"]
        assert all(v[i]==w[i] for i in (0,1,2,4,5,7,8)) and w[3]<=v[3] and w[6]>=v[6]
    if len(sys.argv)>2:reps=reps[:int(sys.argv[2])]
    rows=[]
    for v in reps:
        for attempt in range(1,5):
            try:
                r=test(v);r["attempt"]=attempt;rows.append(r);print(json.dumps(r),flush=True);break
            except AssertionError:
                if attempt==4:raise
    print(json.dumps(dict(status="PASS",systems=len(rows),columns=sum(r["columns"] for r in rows),
                          max_columns=max(r["columns"] for r in rows),max_attempt=max(r["attempt"] for r in rows),
                          input_sha256=hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest())),flush=True)
if __name__=="__main__":main()
