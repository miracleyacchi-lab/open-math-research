import numpy as np
from itertools import combinations,islice
from functools import lru_cache
from base import rank,null,exp,matrix_data,reduced,direct,groups,transfer_gain,qraw
from scipy.optimize import linear_sum_assignment
@lru_cache(None)
def split_bound(a,b,r,x,y,z):
    m=x+y+z
    if m>min(a,b) or r<m:return None
    def p(u):return (a-u)*(b-u)-(m-u)
    t=r-m;n0=p(m);E=[p(x+y)-n0,p(x+z)-n0,p(y+z)-n0]
    v=max(0,t-n0);l=[min(v,n) for n in E]
    lo=max(0,sum(l)-2*v);hi=min(max(0,l[i]+l[j]-v) for i,j in combinations(range(3),2))
    d=max(0,p(z)-t);k0=2*max(0,n0-t)+sum(max(0,n-v) for n in E)-max(0,n0+E[0]-t)
    return max(0,d-k0-hi),min(d,d-k0-lo)
@lru_cache(None)
def gain(a,b,r,m,n):
    ans=transfer_gain(a,b,r,m,n)
    for x in range(1,m//2+1):
        t=split_bound(a,b,r,x,m-x,n)
        if t is not None:ans=max(ans,t[0])
    return ans
@lru_cache(None)
def grid_bound(a,b,r,ms,n):
    p,q=a-n,b-n;d=max(0,qraw(a,b,r,n));l=sum(ms)
    if not d or not ms:return 0
    if l<=max(p,q):return min(d,sum(min(m,p)*min(m,q) for m in ms)-l)
    best=0
    for mode in (0,1):
        grid=np.zeros((p,q),dtype=bool);i=j=0
        for m in sorted(ms,reverse=True):
            u,v=min(m,p),min(m,q)
            grid[np.ix_((i+np.arange(u))%p,(j+np.arange(v))%q)]=1
            i=(i+u)%p;j=(j+(v if mode==0 else 0))%q
        best=max(best,int(grid.sum()))
    return min(d,max(0,best-l))
def matching(a,b,r,M,fun):
    A=np.array([[fun(a,b,r,m,n) if g!=h else -10**6 for h,n in enumerate(M)] for g,m in enumerate(M)])
    ii,jj=linear_sum_assignment(A,maximize=True);return int(A[ii,jj].sum()),dict(zip(ii,jj))
def check(a,b,c,r,p,seed):
    rng=np.random.default_rng(seed);M=groups(r,c);G=np.repeat(np.arange(c),M);I=[np.flatnonzero(G==j) for j in range(c)]
    for attempt in range(20):
        data=matrix_data(a,b,r,p,rng)
        if data is None:continue
        X,Y,V,U=data;P=[np.vstack([U[i] for i in ids]) for ids in I];W=[null(A,p) for A in P];L=[null(A.T,p).T for A in P]
        if all(w.shape[1]==max(0,qraw(a,b,r,m)) for w,m in zip(W,M)):break
    else:raise RuntimeError('nongeneric sample')
    d0=sum(w.shape[1] for w in W);D=a*b-r
    split=exact=grid=improved=grid_exact=0
    for g,h in [(i,j) for i in range(c) for j in range(c) if i!=j]:
        m,n=M[g],M[h]
        for x in range(1,m//2+1):
            t=split_bound(a,b,r,x,m-x,n)
            if t is None:continue
            lb,ub=t;A=null(np.vstack([U[i] for i in I[g][:x]]),p);B=null(np.vstack([U[i] for i in I[g][x:]]),p)
            theta=np.array([0]*x+[1]*(m-x))
            S=L[g]@np.vstack([int(z)*U[i] for i,z in zip(I[g],theta)])@W[h]%p
            got=rank(S,p);want=rank(np.hstack([A,B,W[h]]),p)-rank(np.hstack([A,B]),p)
            assert got==want and lb<=got<=ub,(a,b,c,r,p,g,h,x,got,lb,ub)
            split+=1;exact+=lb==ub;improved+=lb>transfer_gain(a,b,r,m,n)
    for h in range(c):
        if not W[h].shape[1]:continue
        others=[i for i in range(c) if i!=h and M[i]>=2]
        for k in (2,3):
            for gg in islice(combinations(others,k),3):
                ms=tuple(M[g] for g in gg)
                vals=[np.outer(X[i],Y[j]).ravel()@V@W[h]%p for g in gg for i in I[g] for j in I[g] if i!=j]
                got=rank(np.array(vals).reshape((len(vals),W[h].shape[1])),p);lb=grid_bound(a,b,r,ms,M[h])
                assert got>=lb,(a,b,c,r,p,h,gg,got,lb)
                if sum(ms)<=max(a-M[h],b-M[h]):assert got==lb;grid_exact+=1
                grid+=1
    old,_=matching(a,b,r,M,transfer_gain);new,pi=matching(a,b,r,M,gain)
    Z0=np.eye(c,dtype=np.int64)[G];Z1=np.zeros_like(Z0)
    for g,h in pi.items():
        m,n=M[g],M[h];best=transfer_gain(a,b,r,m,n);theta=np.arange(1,m+1)
        for x in range(1,m//2+1):
            t=split_bound(a,b,r,x,m-x,n)
            if t is not None and t[0]>best:best=t[0];theta=np.array([0]*x+[1]*(m-x))
        Z1[I[g],h]=theta
    P1=np.block([[L[g]@np.vstack([Z1[i,h]*U[i] for i in I[g]])@W[h]%p for h in range(c)] for g in range(c)])
    assert rank(P1,p)>=new
    actual=max(rank(reduced(U,(Z0+t*Z1)%p,p),p) for t in (1,2,3));assert actual>=c*D-d0+new
    literal=False
    if a*b*c<=650:
        for t in (1,2,3):
            Z=(Z0+t*Z1)%p;rr=rank(reduced(U,Z,p),p)
            if rr==actual:break
        assert direct(X,Y,Z,p)==r*c+actual;literal=True
    print(dict(shape=(a,b,c),r=r,p=p,split=split,exact=exact,improved=improved,grid=grid,grid_exact=grid_exact,delta=d0,old_bound=d0-old,new_bound=d0-new,actual_defect=c*D-actual,literal=literal),flush=True)
    return np.array([split,exact,improved,grid,grid_exact,int(literal),int(new>old)],dtype=np.int64)
if __name__=='__main__':
    tot=np.zeros(7,dtype=np.int64)
    cases=[(3,3,3),(3,5,5),(4,4,4),(4,4,6),(4,5,7),(5,5,5),(5,8,9),(6,6,6),(6,7,10),(7,8,9),(8,8,14),(8,10,18),(9,10,10),(5,8,20),(6,8,24)]
    for k,sh in enumerate(cases):
        for p in (1009,1013):tot+=check(*sh,exp(*sh),p,20261202+k*100+p)
    print('SUMMARY split exact improved grid grid_exact literal improved_matching',tot.tolist(),flush=True)
