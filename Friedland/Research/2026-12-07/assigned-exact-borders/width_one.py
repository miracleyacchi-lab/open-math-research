"""Exact width-one simultaneous square-border witnesses. NumPy int64 mod p.
All factor entries in the explicit construction are 0 or 1.
"""
from itertools import product
import numpy as np


def ceildiv(x,y): return -(-x//y)

def expected(a,m):return ceildiv(a*m*m,a+2*m-2)

def rmin(a,m,l):
    assert 1<=l<=a<=m
    return ceildiv((a-l)*(2*m-l+1),2)

def construct(a,m,l,r=None):
    assert 1<=l<=a<=m
    b=a-l; rr=rmin(a,m,l)
    if r is None:r=rr
    assert r>=rr
    extra=[]; old=[]
    def unit(n,j):
        v=np.zeros(n,dtype=np.int64);v[j]=1;return v
    def vec(n,ids):
        v=np.zeros(n,dtype=np.int64);v[list(ids)]=1;return v
    # First extra has zero old tails. The other l-1 extra tail differences
    # give the independent constraints p_i(z)+q_i(y)=0.
    extra.append((unit(a,0),unit(m+1,0),unit(m+1,0)))
    k=(l-1)//2; odd=(l-1)%2
    for j in range(k):
        extra.append((unit(a,1+2*j),unit(m+1,0),vec(m+1,[0,1+j])))
        extra.append((unit(a,2+2*j),vec(m+1,[0,1+j]),unit(m+1,0)))
    if odd:extra.append((unit(a,l-1),vec(m+1,[0,k+1]),vec(m+1,[0,k+1])))
    assert len(extra)==l
    def point(ids,y,z):old.append((vec(a,ids),unit(m,y),unit(m,z)))
    if not odd:
        for i in range(l,a):
            for j in range(k,m):point([i],j,j)
    else:
        star=k; E=k+1; assert E<m
        # Pair slices. Each pair has six unknowns on (star,E), three old points.
        for i in range(l,a-1,2):
            for j in range(k+2,m):point([i],j,j);point([i+1],j,j)
            point([i],E,E)
            point([i+1],E,star)
            point([i,i+1],star,E)
        if b%2:
            for j in range(k,m):point([a-1],j,j)
    assert len(old)==rr,(a,m,l,rr,len(old))
    for _ in range(r-rr):old.append((unit(a,0),unit(m,0),unit(m,0)))
    return old,extra

def border_matrix(a,m,l,old,extra):
    # Exactly rows j=0 or k=0, with the old coordinates indexed 1..m.
    rows=[(i,j,k) for i in range(a) for j in range(m+1) for k in range(m+1) if j==0 or k==0]
    I,J,K=np.array(rows).T; cols=[]
    for x,y,z in extra:
        for i in range(a):cols.append((I==i)*y[J]*z[K])
        for j in range(m+1):cols.append((J==j)*x[I]*z[K])
        for k in range(m+1):cols.append((K==k)*x[I]*y[J])
    for x,y,z in old:
        yp=np.r_[0,y];zp=np.r_[0,z]
        cols.append((J==0)*x[I]*zp[K]);cols.append((K==0)*x[I]*yp[J])
    if not cols:return np.zeros((len(rows),0),np.int64)
    return np.asarray(cols,dtype=np.int64).T

def rank_mod(A,p):
    A=np.array(A,dtype=np.int64,copy=True)%p; M,N=A.shape;r=0
    for j in range(N):
        if r==M:break
        nz=np.flatnonzero(A[r:,j])
        if not len(nz):continue
        i=int(nz[0])+r;A[[i,r]]=A[[r,i]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        inds=np.flatnonzero(A[r+1:,j])+r+1
        A[inds,j:]=(A[inds,j:]-A[inds,j:j+1]*A[r,j:])%p
        r+=1
    return r

def random_case(a,m,l,r,p,seed):
    rng=np.random.default_rng(seed)
    old=[(rng.integers(p,size=a),rng.integers(p,size=m),rng.integers(p,size=m)) for _ in range(r)]
    extra=[(rng.integers(p,size=a),np.r_[1,rng.integers(p,size=m)],np.r_[1,rng.integers(p,size=m)]) for _ in range(l)]
    return old,extra

def main():
    n=neg=0
    for a in range(3,11):
      for m in (a,a+1,a+4):
        for l in range(1,a+1):
          r=rmin(a,m,l);old,extra=construct(a,m,l);M=border_matrix(a,m,l,old,extra)
          for p in (2,101):
            rr=rank_mod(M,p);assert rr==a*(2*m+1),(a,m,l,r,p,rr)
            n+=1
          if r and a-l>0:
            for p in (101,):
                old2,extra2=random_case(a,m,l,r-1,p,9182+a*100+m*10+l)
                rr=rank_mod(border_matrix(a,m,l,old2,extra2),p)
                bound=a*(2*m+1)-((a-l)*(2*m-l+1)-2*(r-1))
                assert rr<=bound,(a,m,l,r,p,rr,bound)
                neg+=1
    print('EXPLICIT_FULL_RANK',n,'RANDOM_BELOW_THRESHOLD_UPPER_BOUND',neg,flush=True)
    for a,m in [(7,85),(9,217),(8,33),(10,76),(12,145)]:
        l=expected(a,m+1)-expected(a,m);r=expected(a,m);b=rmin(a,m,l)
        print('TAIL',a,m,'rank',r,'increment',l,'border_min',b,'sufficient',r>=b,flush=True)
    # Verify the actual m=85 parity transition using explicit minimal factors (small sparse matrix).
    a,m,l=7,85,4;r=rmin(a,m,l);old,extra=construct(a,m,l);M=border_matrix(a,m,l,old,extra)
    rr=rank_mod(M,101);assert rr==a*(2*m+1)
    print('LITERAL_ODD_TAIL_BORDER',a,m,l,r,M.shape,rr,flush=True)
if __name__=='__main__':main()
