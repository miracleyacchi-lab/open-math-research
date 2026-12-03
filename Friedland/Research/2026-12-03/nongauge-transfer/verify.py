"""Exact finite-field regressions of split and masked non-gauge transfer.
The general mathematical proofs are in THEOREM.md, not inferred from samples.
"""
import numpy as np
from base import null, rank, direct, matrix_data

def triple_formula(a,b,r,x,y,z):
    m=x+y+z; t=r-m
    assert m<=min(a,b) and t>=0
    def p(u):return (a-u)*(b-u)-(m-u)
    n0=p(m); ns=[p(x+y)-n0,p(x+z)-n0,p(y+z)-n0]
    v=max(0,t-n0); es=[min(v,n) for n in ns]
    tau=max(0,sum(es)-2*v)
    k0=2*max(0,n0-t)+sum(max(0,n-v) for n in ns)-max(0,n0+ns[0]-t)
    dt=max(0,p(z)-t)
    return dt-k0-tau

def forms(X,Y,p):
    a=X.shape[1]; b=Y.shape[1]
    L=np.array([np.outer(x,y).ravel() for x,y in zip(X,Y)])
    V=null(L,p); N=[]
    for x,y in zip(X,Y):
        U=np.vstack([np.kron(np.eye(a,dtype=np.int64),y.reshape(1,-1)),np.kron(x.reshape(1,-1),np.eye(b,dtype=np.int64))])@V%p
        N.append(null(U,p))
    return V,N

def intersection(N,p):
    return null(np.vstack([null(M.T,p).T for M in N]),p)

def generic_triple(a,b,r,x,y,z,p,rng):
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    V,N=forms(X,Y,p)
    W=[intersection(N[start:end],p) for start,end in [(0,x),(x,x+y),(x+y,x+y+z)]]
    return rank(np.hstack(W),p)-rank(np.hstack(W[:2]),p)

def masked_data(a,b,r,k,p,rng):
    s=a+b-2;q=a*b-r-s; ell=s-q-2; m=2*k+1;t=r-m
    assert 1<=q<=s-2 and m<=min(a,b) and ell<=b-3 and k*ell<=t
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    X[:m]=np.eye(a,dtype=np.int64)[:m];Y[:m]=np.eye(b,dtype=np.int64)[:m]
    for g in range(k):
        i,j=2*g+1,2*g+2
        for l in range(m+g*ell,m+(g+1)*ell):
            X[l]=0;X[l,[i,j]]=rng.integers(1,p,2,dtype=np.int64);Y[l,[i,j]]=0
    return X,Y

def star_gain(X,Y,k,p):
    V,N=forms(X,Y,p); T=N[0]; donor_constraints=[]
    for g in range(k):
        i,j=2*g+1,2*g+2
        H=np.hstack([N[i],N[j]])
        assert rank(H,p)==H.shape[1], 'donor intersection nonzero'
        donor_constraints.append(null(H.T,p).T@T%p)
    return T.shape[1],rank(np.vstack(donor_constraints),p)

def masked_equations_check(X,Y,k,p):
    a=X.shape[1];b=Y.shape[1];r=len(X);s=a+b-2;q=a*b-r-s;ell=s-q-2;m=2*k+1;t=r-m
    coords=[(i,j) for i in range(a) for j in range(b) if not(i==j and i<m)]
    L=np.array([[x[i]*y[j]%p for i,j in coords] for x,y in zip(X[m:],Y[m:])],dtype=np.int64)
    for g in range(k):
        i,j=2*g+1,2*g+2; A=[h for h,(u,v) in enumerate(coords) if u not in (i,j) and v not in (i,j)]
        assert len(A)==t-ell
        assert rank(L[:,A],p)==t-ell
        assert not np.any(L[g*ell:(g+1)*ell,A])
    target=[h for h,(u,v) in enumerate(coords) if u!=0 and v!=0];loc=[coords[h] for h in target]
    assert rank(L[:,target],p)==t
    R=[*L[:,target]]
    for g in range(k):
        i,j=2*g+1,2*g+2
        for uv in [(i,j),(j,i)]:R.append(np.array([int(uv==uv0) for uv0 in loc],dtype=np.int64))
        for row in range(m+g*ell,m+(g+1)*ell):
            for u in (i,j):R.append(np.array([Y[row,v] if u==u0 else 0 for u0,v in loc],dtype=np.int64))
    assert rank(np.array(R),p)==min(t+q,t+k*(s-q))
    return k

def global_test(a,b,k,p,rng,do_direct):
    s=a+b-2;u=s//(k+1);r=a*b-(2*k+1)*u;c=(k+1)*r//(2*k+1);l=r//(2*k+1)
    assert s==(k+1)*u and r==(2*k+1)*l and r*(s+c)==a*b*c
    for attempt in range(6):
        data=matrix_data(a,b,r,p,rng)
        if data is None:continue
        X,Y,V,U=data;Z=np.zeros((r,c),dtype=np.int64)
        for g in range(l):
            ib=g*(2*k+1); cb=g*(k+1);Z[ib,cb]=1
            for j in range(k):
                i=ib+1+2*j;Z[i:i+2,cb+1+j]=1;Z[i+1,cb]=1
        try:
            N=[null(u0,p) for u0 in U]
            for g in range(l):
                ib=g*(2*k+1);T=N[ib];R=[]
                assert T.shape[1]==k*u
                for j in range(k):
                    i=ib+1+2*j;H=np.hstack([N[i],N[i+1]])
                    assert rank(H,p)==H.shape[1]
                    R.append(null(H.T,p).T@T%p)
                assert rank(np.vstack(R),p)==T.shape[1]
            if do_direct:assert direct(X,Y,Z,p)==a*b*c
        except AssertionError:continue
        print('GLOBAL',a,b,c,r,'k',k,'p',p,'clusters',l,'target',a*b*c,'literal',do_direct,'attempt',attempt+1,flush=True)
        return l, int(do_direct)
    raise AssertionError(('global fail',a,b,k,p))

def main():
    triples=[(4,4,8,1,1,1),(5,6,15,1,1,1),(6,7,21,1,2,2),(7,8,27,2,2,3),(8,9,36,1,3,2),(8,10,50,2,3,3),(6,6,10,2,2,2),(5,8,18,1,1,2),(7,11,33,1,2,3),(4,6,12,1,2,1),(7,7,28,1,1,1),(5,10,25,1,1,2)]
    stars=[]
    for a,b,k in [(4,4,1),(4,6,1),(5,6,2),(5,9,2),(7,7,3),(7,11,3),(9,13,4),(10,16,4),(11,15,5)]:
        s=a+b-2
        for q in sorted({max(1,s//3),s//2,min(s-2, k*s//(k+1)),s-2}):
            r=a*b-s-q;ell=s-q-2;m=2*k+1
            if ell<=b-3 and k*ell<=r-m:stars.append((a,b,r,k))
    ntrip=nstar=nmasks=nglob=nlit=0
    for p in (1009,1013):
        rng=np.random.default_rng(2026120306+p)
        for case in triples:
            want=triple_formula(*case)
            v=generic_triple(*case,p,rng);assert v==want,(case,p,v,want)
            ntrip+=1;print('TRIPLE',case,'p',p,'gain',v,flush=True)
        for a,b,r,k in stars:
            s=a+b-2;q=a*b-r-s;want=min(q,k*(s-q))
            X,Y=masked_data(a,b,r,k,p,rng)
            nmasks+=masked_equations_check(X,Y,k,p)
            assert star_gain(X,Y,k,p)==(q,want)
            X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
            assert star_gain(X,Y,k,p)==(q,want)
            nstar+=1;print('STAR',a,b,r,k,'p',p,'gain',want,'q',q,flush=True)
        for a,b,k in [(4,6,1),(5,6,2),(7,7,3),(9,13,4),(11,15,5)]:
            c0=(k+1)*(a*b-(2*k+1)*((a+b-2)//(k+1)))//(2*k+1)
            l,j=global_test(a,b,k,p,rng,a*b*c0<=850);nglob+=l;nlit+=j
    print('SUMMARY triples',ntrip,'star_special_and_generic_pairs',nstar,'masked_donor_checks',nmasks,'global_clusters',nglob,'literal_full_jacobians',nlit,flush=True)

if __name__=='__main__':main()
