"""Exact finite-field tests for multi-primary elimination. Python 3 + NumPy."""
import numpy as np

def rref(M,p,full=False):
    A=np.array(M,dtype=np.int64,copy=True)%p
    n,d=A.shape; piv=[]; i=0
    for j in range(d):
        ids=np.flatnonzero(A[i:,j])
        if not len(ids): continue
        l=i+int(ids[0]); A[[i,l]]=A[[l,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        if full:
            ix=np.flatnonzero(A[:,j]); ix=ix[ix!=i]
        else: ix=np.flatnonzero(A[i+1:,j])+i+1
        A[ix,j:]=(A[ix,j:]-A[ix,j,None]*A[i,j:])%p
        piv.append(j); i+=1
        if i==n: break
    return A,piv

def rank(M,p): return len(rref(M,p)[1])
def null(M,p):
    A,ps=rref(M,p,True);d=A.shape[1]
    fs=[j for j in range(d) if j not in ps];N=np.zeros((d,len(fs)),dtype=np.int64)
    N[fs,np.arange(len(fs))]=1
    for i,j in enumerate(ps): N[j,:]=-A[i,fs]%p
    assert not np.any(np.asarray(M)@N%p)
    return N

def matrix(rows,d):
    return np.asarray(rows,dtype=np.int64).reshape(len(rows),d)

def setup(A,B,C,ms,U,p,seed):
    r=sum(ms); rng=np.random.default_rng(seed)
    groups=np.split(np.arange(r),np.cumsum(ms)[:-1])
    X=rng.integers(0,p,(r,A)); Z=rng.integers(0,p,(r,C))
    alpha=rng.integers(1,p,(B,B))
    XQ=[];ZQ=[];ZF=[];q=[];d=[];s=[];unlabels=[]
    for j in range(B):
        un=np.array([int(i) for g in range(B) if j in U[g] for i in groups[g]],dtype=int)
        Q=null(X[groups[j]],p); D=null(Z[np.concatenate([groups[j],un])],p)
        V=null(Z[groups[j]],p)
        assert Q.shape[1]==A-ms[j] and V.shape[1]==C-ms[j]
        assert D.shape[1]==max(0,C-ms[j]-len(un))
        XQ.append(X@Q%p);ZQ.append(Z@D%p);ZF.append(Z@V%p)
        q.append(Q.shape[1]);d.append(D.shape[1]);s.append(V.shape[1]);unlabels.append(set(un))
    return X,Z,alpha,groups,XQ,ZQ,ZF,q,d,s,unlabels

def reduced(data,ms,U,P,p):
    X,Z,alpha,groups,XQ,ZQ,ZF,q,d,s,unlabels=data
    B=len(ms);r=len(X);off=np.cumsum([0]+[a*b for a,b in zip(q,d)]);dim=int(off[-1])
    rows=[];excess=0;local=0;diagRanks=[]
    for j in range(B):
        dr=[]
        for i in range(r):
            if i in unlabels[j] or i in groups[j]:continue
            v=np.outer(XQ[j][i],ZQ[j][i]).ravel()%p
            dr.append(v);row=np.zeros(dim,dtype=np.int64);row[off[j]:off[j+1]]=v;rows.append(row)
        dj=rank(matrix(dr,q[j]*d[j]),p)
        assert dj==min(q[j]*d[j],r-ms[j]-len(unlabels[j]))
        diagRanks.append(dj)
    for g in range(B):
        for i in groups[g]:
            ls=groups[g][groups[g]!=i]
            mats=[XQ[j][ls]@null(XQ[j][i:i+1],p)%p for j in sorted(U[g])]
            mat=np.concatenate(mats,axis=1) if mats else np.zeros((len(ls),0),dtype=np.int64)
            L=null(mat.T,p);u=sum(q[j]-1 for j in U[g])
            assert mat.shape[1]==u and len(ls)-L.shape[1]==min(len(ls),u)
            local+=1;excess+=max(0,u-len(ls))
            for l in L.T:
                row=np.zeros(dim,dtype=np.int64)
                for j in sorted(P[g]):
                    row[off[j]:off[j+1]]=alpha[g,j]*np.outer(l@XQ[j][ls]%p,ZQ[j][i]).ravel()%p
                rows.append(row)
    R=rank(matrix(rows,dim),p)
    return dim,R,excess,local,sum(diagRanks)

def literal(data,ms,U,P,p,eps=7):
    # Actual augmented tangent limit at nonzero scaling. No virtual columns.
    X,Z,alpha,groups,XQ,ZQ,ZF,q,d,s,unlabels=data
    B=len(ms);r=len(X);off=np.cumsum([0]+[a*b for a,b in zip(q,s)]);dim=int(off[-1]);rows=[]
    for j in range(B):
        for i in range(r):
            if i in groups[j]:continue
            row=np.zeros(dim,dtype=np.int64);row[off[j]:off[j+1]]=np.outer(XQ[j][i],ZF[j][i]).ravel()%p;rows.append(row)
    for g in range(B):
        for i in groups[g]:
            for l in groups[g]:
                if i==l:continue
                row=np.zeros(dim,dtype=np.int64)
                for j in sorted(U[g]|P[g]):
                    scale=pow(eps,-1,p) if j in U[g] else 1
                    row[off[j]:off[j+1]]=int(alpha[g,j])*scale*np.outer(XQ[j][l],ZF[j][i]).ravel()%p
                rows.append(row)
    return dim,rank(matrix(rows,dim),p)

def dense(data,ms,U,P,p,eps=7):
    # Literal original tangent vectors at T=1, not the augmented limit.
    X,Z,alpha,groups,*_=data
    r,A=X.shape;C=Z.shape[1];B=len(ms)
    Y=np.zeros((r,B),dtype=np.int64);rows=[]
    for g in range(B):
        for ti,i in enumerate(groups[g],1):
            Y[i,g]=1
            for j in U[g]|P[g]:
                Y[i,j]=ti*int(alpha[g,j])*(pow(eps,-1,p) if j in U[g] else 1)%p
    for i in range(r):
        for a in range(A):
            row=np.zeros((A,B,C),dtype=np.int64);row[a,:,:]=np.outer(Y[i],Z[i]);rows.append(row.ravel())
        for b in range(B):
            row=np.zeros((A,B,C),dtype=np.int64);row[:,b,:]=np.outer(X[i],Z[i]);rows.append(row.ravel())
        for c in range(C):
            row=np.zeros((A,B,C),dtype=np.int64);row[:,:,c]=np.outer(X[i],Y[i]);rows.append(row.ravel())
    return A*B*C,rank(matrix(rows,A*B*C),p)

def check_cuts(A,B,C,ms,U,P):
    q=[A-m for m in ms];r=sum(ms)
    u=[sum(ms[g] for g in range(B) if j in U[g]) for j in range(B)]
    d=[max(0,C-ms[j]-u[j]) for j in range(B)]
    E=[max(0,q[j]*d[j]-(r-ms[j]-u[j])) for j in range(B)]
    L=[max(0,ms[g]-1-sum(q[j]-1 for j in U[g])) for g in range(B)]
    for mask in range(1<<B):
        J={j for j in range(B) if mask>>j&1}
        assert sum(E[j] for j in J)<=sum(ms[g]*min(L[g],sum(q[j]-1 for j in J&P[g])) for g in range(B))
    return 1<<B

CASES=[
 (12,5,35,42,[[1,2,3],[4],[3,4],[0],[0,1,2]]),
 (15,5,32,48,[[4],[0,3],[],[1,2],[3]]),
 (6,6,14,21,[[4],[3],[5],[0,2],[1],[3]]),
 (10,7,27,45,[[4],[2,4],[5,6],[1,6],[0,5],[3],[3]]),
 (8,9,39,52,[[1,5,6,7],[0,7,8],[0,4,5,8],[0,4,7],[2,3,8],[2,3,4,6],[5,7,8],[1],[1,2,3,6]]),
 (15,7,22,55,[[5],[6],[1],[0],[3],[2],[4]])]

def main():
    total=0;checks=0;cutcount=0
    for A,B,C,r,uu in CASES:
        assert r*(A+B+C-2)==A*B*C and all(r%j for j in (A,B,C))
        ms=[r//B+(g<r%B) for g in range(B)]
        U=list(map(set,uu));P=[set(range(B))-{g}-U[g] for g in range(B)]
        cutcount+=check_cuts(A,B,C,ms,U,P)
        for p in (1009,1013):
            data=setup(A,B,C,ms,U,p,123)
            D,R,e,n,diag=reduced(data,ms,U,P,p)
            print('REDUCED',A,B,C,'r',r,'p',p,'dim/rank',D,R,'excess',e,'diag',diag,'checks',n,flush=True)
            assert D==R and e==0
            total+=1;checks+=n
            D0,R0=literal(data,ms,U,P,p)
            print('LITERAL AUGMENTED',D0,R0,flush=True);assert D0==R0
            if A==6 and B==6:
                D1,R1=dense(data,ms,U,P,p)
                print('ORIGINAL',D1,R1,flush=True);assert D1==R1
    # Over-budget negative control: virtual kernel cannot be discarded.
    A,B,C,ms=6,4,12,[2,2,2,2];U=[{1,2,3},set(),set(),set()]
    P=[set(range(B))-{g}-U[g] for g in range(B)]
    for p in (1009,1013):
        data=setup(A,B,C,ms,U,p,123)
        D,R,e,n,diag=reduced(data,ms,U,P,p)
        assert e==16  # 2*(3*(4-1)-(2-1))
        print('EXCESS CONTROL',p,'excess',e,'remaining',D-R,flush=True)
    print('PASS',total,'multi-primary witnesses;',checks,'local projections;',cutcount,'subset cuts (once per layout)',flush=True)

if __name__=='__main__': main()
