"""Exact modular check of vector-valued collision limits; no float ranks."""
import numpy as np
from random import Random


def rref(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p
    i=0; piv=[]
    for j in range(A.shape[1]):
        nz=np.flatnonzero(A[i:,j]);
        if not len(nz): continue
        k=i+int(nz[0]); A[[i,k]]=A[[k,i]]
        A[i]=(A[i]*pow(int(A[i,j]),-1,p))%p
        ids=np.flatnonzero(A[:,j]); ids=ids[ids!=i]
        A[ids]=(A[ids]-A[ids,j,None]*A[i])%p
        piv.append(j); i+=1
        if i==A.shape[0]: break
    return A,piv


def rank(A,p): return len(rref(A,p)[1])


def null(A,p):
    R,piv=rref(A,p); free=[j for j in range(R.shape[1]) if j not in piv]
    N=np.zeros((R.shape[1],len(free)),dtype=np.int64)
    N[free,range(len(free))]=1
    if piv: N[piv,:]=-R[:len(piv),free]%p
    return N


def bound(a,b,c,ms,ts):
    r=sum(ms); q=[a-m for m in ms]; s=[c-m for m in ms]
    active=[sum(ms[i] for i in range(b) if j in ts[i]) for j in range(b)]
    assert all(j not in ts[j] and len(set(ts[j]))==len(ts[j]) for j in range(b))
    assert all(q[j]>=1 and 0<=active[j]<=s[j] for j in range(b))
    loss=sum(q[j]*s[j] for j in range(b))-sum(active)
    loss-=sum(ms[i]*min(ms[i]-1,sum(q[j]-1 for j in ts[i])) for i in range(b) if ms[i])
    loss-=sum(min(r-ms[j]-active[j],q[j]*(s[j]-active[j])) for j in range(b))
    return loss


def check(a,b,c,ms,ts,p,literal=False,attempt=0):
    r=sum(ms); rng=Random(20261207+a*1009+b*37+c*3+p+7919*attempt)
    def rnd(n,k): return np.array([[rng.randrange(p) for _ in range(k)] for _ in range(n)],dtype=np.int64)
    X=rnd(r,a); Z=rnd(r,c); I=[]; g=[]; off=0
    for i,m in enumerate(ms): I.append(list(range(off,off+m))); g.extend([i]*m); off+=m
    V=np.zeros((r,b),dtype=np.int64)
    for i in range(b):
        if I[i] and ts[i]: V[np.ix_(I[i],ts[i])]=rnd(ms[i],len(ts[i]))
    XX=[]; ZZ=[]; starts=[0]
    for j in range(b):
        NX=null(X[I[j]],p); NZ=null(Z[I[j]],p)
        assert NX.shape[1]==a-ms[j] and NZ.shape[1]==c-ms[j]
        XX.append(X@NX%p); ZZ.append(Z@NZ%p)
        starts.append(starts[-1]+NX.shape[1]*NZ.shape[1])
    rows=[]
    def blockrow(parts):
        row=np.zeros(starts[-1],dtype=np.int64)
        for j,l,i,coef in parts:
            row[starts[j]:starts[j+1]]=(coef*np.outer(XX[j][l],ZZ[j][i]).ravel())%p
        return row
    for j in range(b):
        for i in range(r):
            if g[i]!=j: rows.append(blockrow([(j,i,i,1)]))
    for j in range(b):
        for i in I[j]:
            for l in I[j]:
                if i!=l: rows.append(blockrow([(u,l,i,int(V[l,u]-V[i,u])) for u in ts[j]]))
    R=rank(rows,p); actual=starts[-1]-R; upper=bound(a,b,c,ms,ts)
    dimension=max(0,a*b*c-r*(a+b+c-2))
    if actual>upper and attempt<3:
        print(f"retry {a}x{b}x{c} p={p} attempt={attempt} corank={actual} bound={upper}",flush=True)
        return check(a,b,c,ms,ts,p,literal,attempt+1)
    assert dimension<=actual<=upper,(actual,dimension,upper)
    out=f'{a}x{b}x{c} r={r} p={p} t={list(map(len,ts))} quotient={starts[-1]} rank={R} corank={actual} bound={upper} dimlower={dimension}'
    if literal:
        Y=V.copy(); Y[np.arange(r),g]+=1; Y%=p
        full=[]
        for i in range(r):
            for j in range(a):
                row=np.zeros((a,b,c),dtype=np.int64); row[j,:,:]=np.outer(Y[i],Z[i])%p; full.append(row.ravel())
            for j in range(b):
                row=np.zeros((a,b,c),dtype=np.int64); row[:,j,:]=np.outer(X[i],Z[i])%p; full.append(row.ravel())
            for j in range(c):
                row=np.zeros((a,b,c),dtype=np.int64); row[:,:,j]=np.outer(X[i],Y[i])%p; full.append(row.ravel())
        FR=rank(full,p); assert dimension<=a*b*c-FR<=upper
        out+=f' literal_T1_rank={FR} literal_corank={a*b*c-FR}'
    print(out,flush=True)


def uniform(a,b,c,m,t,p,literal=False):
    check(a,b,c,[m]*b,[[(j+i)%b for i in range(1,t+1)] for j in range(b)],p,literal)

if __name__=='__main__':
    for p in [1009,1013]:
        for a,b,c,m,t,literal in [(5,5,12,3,2,True),(5,7,15,3,2,True),(6,6,20,4,3,True),(7,7,30,5,4,False),(8,9,25,5,2,False),(10,10,42,7,3,False),(6,6,17,4,3,False),(6,6,23,4,3,False),(7,7,20,4,1,False),(7,7,23,4,2,False)]:
            uniform(a,b,c,m,t,p,literal)
        # Nonuniform all-label tests, including heterogeneous capacities.
        check(6,6,15,[3,4,3,4,3,4],[[1],[2,4],[3],[0,4],[5],[0,2]],p,False)
        check(5,6,10,[2,3,2,3,2,3],[[1],[2,4],[3],[0,4],[5],[0,2]],p,False)
