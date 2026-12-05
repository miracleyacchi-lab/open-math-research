import numpy as np
from itertools import combinations
import random

def rref(a,p):
    a=np.asarray(a,dtype=np.int64).copy(); m,n=a.shape; piv=[]; k=0
    for j in range(n):
        nz=np.flatnonzero(a[k:,j]%p)
        if not len(nz): continue
        z=k+int(nz[0]); a[[k,z]]=a[[z,k]]; a[k]=a[k]*pow(int(a[k,j]),-1,p)%p
        fac=a[:,j].copy(); fac[k]=0; a=(a-fac[:,None]*a[k])%p
        piv.append(j); k+=1
        if k==m: break
    return a[:k],piv

def basis(a,p): return rref(a,p)[0]
def rank(a,p): return len(basis(a,p))
def inter(a,b,p): return len(a)+len(b)-rank(np.vstack([a,b]),p)
def null(a,p):
    rr,piv=rref(a,p); n=a.shape[1]; free=[j for j in range(n) if j not in piv]
    q=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        q[i,j]=1; q[i,piv]=-rr[:,j]%p
    return q

def intersection(a,b,p):
    rel=null(np.vstack([a,b]).T,p)
    return basis(rel[:,:len(a)]@a%p,p)
def outer(x,y): return np.outer(x,y).ravel()

def test(a,b,r,u,p,seed):
    rng=np.random.default_rng(seed)
    # Vandermonde x and y with independent distinct nodes, exact full spark by Vandermonde.
    x=np.array([[pow(int(z),j,p) for j in range(a)] for z in rng.choice(np.arange(1,p),r,replace=False)])
    y=np.array([[pow(int(z),j,p) for j in range(b)] for z in rng.choice(np.arange(1,p),r,replace=False)])
    e,ep=rref(np.array([outer(x[i],y[i]) for i in range(r)]),p)
    assert len(e)==r
    free=[j for j in range(a*b) if j not in ep]
    def quotient(q):
        q=np.atleast_2d(q); return ((q-q[:,ep]@e)%p)[:,free]
    T=[basis(quotient(np.array([outer(v,y[i]) for v in np.eye(a,dtype=int)]+[outer(x[i],v) for v in np.eye(b,dtype=int)])),p) for i in range(r)]
    assert all(len(t)==a+b-2 for t in T)
    subsets=0
    for k in range(1,u+2):
        for I in combinations(range(r),k):
            actual=rank(np.vstack([T[i] for i in I]),p)
            expect=k*(a+b-k-1)
            if actual!=expect:
                print('SKIP nongeneric subset',a,b,r,u,p,I,actual,expect,flush=True); return None
            subsets+=1
    sharp=0; tests=0; equality=0; nonzero=0
    crosses=[basis(quotient(np.array([outer(x[i],y[j]),outer(x[j],y[i])])),p) for i,j in combinations(range(r),2)]
    assert all(len(c)==2 for c in crosses)
    def classify(z):
        zr,zp=rref(z,p)
        pieces=[]
        for c in crosses:
            residual=(c-c[:,zp]@zr)%p
            if rank(residual,p)<2:
                q=basis(null(residual.T,p)@c%p,p)
                if len(q): pieces.append(q)
        assert pieces and sum(map(len,pieces))==len(z)
        assert rank(np.vstack(pieces),p)==len(z)
    for q in range(1,u+1):
        z=basis(quotient(np.array([outer(x[0],y[j]) for j in range(1,q+1)])),p)
        assert len(z)==q and sum(inter(z,t,p) for t in T)==2*q; sharp+=1; classify(z); equality+=1
        for j in range(24):
            vec=[]
            for k in range(q):
                i=int(rng.integers(r)); l=int(rng.integers(r-1)); l+=l>=i
                if j%3==0: v=quotient(outer(x[i],y[l]))[0]
                elif j%3==1: v=rng.integers(p,size=len(T[i]))@T[i]%p
                else: v=rng.integers(p,size=len(free))
                vec.append(v)
            z=basis(np.array(vec),p); count=sum(inter(z,t,p) for t in T)
            assert count<=2*len(z),(a,b,r,u,p,count,len(z)); tests+=1
            if len(z)>0 and count==2*len(z):
                classify(z); equality+=1
            if count: nonzero+=1
        # Mixed (not coordinate) cross lines and direct sums thereof.
        vec=[]
        for j in range(1,q+1):
            vec.append(quotient(outer(x[0],y[j])+int(rng.integers(1,p))*outer(x[j],y[0]))[0])
        z=basis(np.array(vec),p)
        assert len(z)==q and sum(inter(z,t,p) for t in T)==2*q
        classify(z); equality+=1; sharp+=1
    print('PASS',a,b,r,u,p,'subsets',subsets,'spaces',tests,'sharp',sharp,'equality',equality,'nonzero sampled',nonzero,flush=True)
    return subsets,tests,sharp,equality,nonzero

if __name__=='__main__':
    totals=[0,0,0,0,0]; passed=skipped=0
    for a,b,r,u in [(5,6,7,1),(6,7,8,2),(7,8,10,2),(7,8,10,3),(8,9,12,3),(9,10,13,3),(5,6,12,1),(6,6,14,1)]:
        assert 2*u+1<=a and (u+1)*(a+b-2-u)<=a*b-r
        for p in [1009,1013]:
            result=test(a,b,r,u,p,61206+a*100+b)
            if result is None: skipped+=1; continue
            passed+=1; totals=[a+b for a,b in zip(totals,result)]
    print('TOTAL',passed,skipped,*totals)
