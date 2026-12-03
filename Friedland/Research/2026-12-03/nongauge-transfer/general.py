"""Exact verification of the arbitrary-size non-gauge star lemma."""
import numpy as np
from base import null, rank
from verify import forms, intersection

def test(a,b,r,n,ms,p,rng):
    M=n+sum(ms); t=r-M; D=a*b-r; s=a+b-2
    assert M<=min(a,b) and t>=0
    raw=lambda m:(a-m)*(b-m)-(r-m)
    delta=raw(n); assert delta>0
    ell=[max(0,-raw(m)) for m in ms]
    assert sum(ell)<=t
    assert all(e<=m//2*(b-m-n) for m,e in zip(ms,ell))
    assert all(ell[h]<=ms[h]*(b-ms[h]-ms[g]) for g in range(len(ms)) for h in range(len(ms)) if h!=g)
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    X[:M]=np.eye(a,dtype=np.int64)[:M];Y[:M]=np.eye(b,dtype=np.int64)[:M]
    groups=[];j=n;start=M
    for m,e in zip(ms,ell):
        ids=np.arange(j,j+m);groups.append(ids);j+=m
        X[start:start+e]=0;X[np.ix_(np.arange(start,start+e),ids)]=rng.integers(1,p,(e,m),dtype=np.int64)
        Y[np.ix_(np.arange(start,start+e),ids)]=0;start+=e
    want=min(delta,sum(m*(m-1)+e for m,e in zip(ms,ell)))
    def gain(X,Y):
        V,N=forms(X,Y,p); d=V.shape[1]; W=intersection(N[:n],p)
        assert d==D and W.shape[1]==delta
        eq=[]
        for g,ids in enumerate(groups):
            U=[null(N[i].T,p).T for i in ids]
            A=np.vstack(U);B=np.vstack([int(j)*u for j,u in enumerate(U)])%p
            assert d-rank(A,p)==max(0,raw(len(ids)))
            eq.append(null(A.T,p).T@B@W%p)
        return rank(np.vstack(eq),p)
    assert gain(X,Y)==want
    X=rng.integers(0,p,(r,a),dtype=np.int64);Y=rng.integers(0,p,(r,b),dtype=np.int64)
    assert gain(X,Y)==want
    print('GENERAL',a,b,r,'receiver',n,'sources',ms,'ell',ell,'delta',delta,'gain',want,'p',p,flush=True)
    return int(any(ell)),int(any(raw(m)>0 for m in ms))

def main():
    # Includes mixed positive- and zero-kernel donors, with >2 points per donor.
    cases=[]
    for a,b,n,ms in [(7,9,1,[2,3]),(8,12,2,[2,3]),(9,12,1,[3,4]),(10,12,2,[3,3]),(12,15,2,[2,3,4]),(12,18,3,[3,3]),(14,18,2,[4,5])]:
        for r in range(max(n+sum(ms),a*b-8*(a+b)),a*b-(a+b-2)+1):
            raw=lambda m:(a-m)*(b-m)-(r-m)
            if raw(n)<=0:continue
            el=[max(0,-raw(m)) for m in ms]
            if sum(el)>r-n-sum(ms):continue
            if any(e>m//2*(b-m-n) for e,m in zip(el,ms)):continue
            if any(el[h]>ms[h]*(b-ms[h]-ms[g]) for h in range(len(ms)) for g in range(len(ms)) if g!=h):continue
            cases.append((a,b,r,n,ms))
    select=[]
    seen=set()
    for a,b,r,n,ms in cases:
        raw=lambda m:(a-m)*(b-m)-(r-m)
        el=[max(0,-raw(m)) for m in ms]
        C=sum(m*(m-1)+e for m,e in zip(ms,el))
        key=(a,b,n,tuple(ms),tuple(e>0 for e in el),tuple(raw(m)>0 for m in ms),C>=raw(n))
        if key not in seen:
            seen.add(key);select.append((a,b,r,n,ms))
    N=ng=pos=0
    for p in (1009,1013):
        rng=np.random.default_rng(2026120309+p)
        for a,b,r,n,ms in select:
            x,y=test(a,b,r,n,ms,p,rng);N+=1;ng+=x;pos+=y
    print('SUMMARY generalized_cases',N,'with_nongauge',ng,'with_positive_kernel_donor',pos,flush=True)
if __name__=='__main__':main()
