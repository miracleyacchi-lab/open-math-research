"""Exact verification of Fourier frequency masks. No floating point arithmetic."""
from collections import Counter
from random import Random
from math import isqrt
import numpy as np


def rank(A,p):
    A=np.array(A,dtype=np.int64).copy()%p
    m,n=A.shape; r=0
    for j in range(n):
        if r==m: break
        nz=np.flatnonzero(A[r:,j])
        if not len(nz): continue
        i=r+int(nz[0]); A[[r,i]]=A[[i,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        A[r+1:,j:]=(A[r+1:,j:]-A[r+1:,j:j+1]*A[r:r+1,j:])%p
        r+=1
    return r


def field(k):
    p=1+((1000+k-1)//k)*k
    while any(p%d==0 for d in range(2,isqrt(p)+1)):p+=k
    z=next(t for t in range(2,p) if pow(t,k,p)==1 and len({pow(t,i,p) for i in range(k)})==k)
    return p,z


def mask(k,L,P):
    return {( (P[s]+i)%k,(s-P[s]-i)%k) for s in range(k) for i in range(L[s]+1)}


def graph(k,window,L,P):
    par=list(range(2*k))
    def find(i):
        while par[i]!=i:par[i]=par[par[i]];i=par[i]
        return i
    E=0
    for s in window:
        for i in range(L[s]):
            a=(P[s]+i)%k;b=k+(s-a-1)%k
            par[find(a)]=find(b);E+=1
    c=Counter(find(i) for i in range(2*k));r=Counter(find(i) for i in range(k))
    h=len(c);beta=int(all(2*r[i]==n for i,n in c.items()))
    return E,2*k-h-beta,h,beta


def mode_matrix(k,window,C):
    cells=sorted((a,b) for a,b in C if (a+b)%k in window)
    M=np.zeros((2*k+len(window),len(cells)),np.int64)
    for j,(a,b) in enumerate(cells):
        M[a,j]=M[k+b,j]=M[2*k+window.index((a+b)%k),j]=1
    return M


def actual(k,w,C,p,z):
    probes=sorted(set((a,b) for a in range(k) for b in range(k))-C)
    cells=[(i,j) for i in range(k) for j in range(k) if i!=j]
    M=np.zeros((len(probes)*w,len(cells)*(w-2)),np.int64)
    for j,(i,h) in enumerate(cells):
        u,v=pow(z,i,p),pow(z,h,p);f=np.array([u*v,-u-v,1],np.int64)%p
        for n,(a,b) in enumerate(probes):
            coef=pow(z,-a*i-b*h,p)
            for l in range(w-2):M[n*w+l:n*w+l+3,j*(w-2)+l]=coef*f%p
    return rank(M,p)


def predicted(k,w,C,p,L=None,P=None):
    D=k*(k-1)*(w-2);ker=0
    for d in range(k):
        win=[(d-l)%k for l in range(w)]
        M=mode_matrix(k,win,C);r=rank(M,p)
        if L is not None:
            E,R,h,beta=graph(k,win,L,P)
            assert M.shape[1]==w+E and r==w+R
        ker+=M.shape[1]-r
    return D-ker


def main():
    rng=Random(20261205);direct=modechecks=0
    for k in range(3,9):
        p,z=field(k);assert p>k
        for w in range(2,k+1):
            for trial in range(5):
                if trial<3:
                    L=[rng.randrange(k) for _ in range(k)];P=[rng.randrange(k) for _ in range(k)]
                    C=mask(k,L,P)
                else:
                    L=P=None;C={(a,b) for a in range(k) for b in range(k) if rng.randrange(2)}
                x=predicted(k,w,C,p,L,P);y=actual(k,w,C,p,z)
                assert x==y,(k,w,x,y)
                direct+=1;modechecks+=k
    print('PASS direct actual Fourier matrices',direct,'mode matrices',modechecks)
    # All odd k>=5: w=k-1, 3 retained cells per anti-diagonal; exact full rank.
    cycles=0
    for k in range(5,102,2):
        w=k-1;L=[2]*k;P=[2*s%k for s in range(k)]
        for missing in range(k):
            E,R,h,beta=graph(k,[s for s in range(k) if s!=missing],L,P)
            assert (E,R,h,beta)==(2*k-2,2*k-2,2,0);cycles+=1
    print('PASS odd cycle construction',49,'widths',cycles,'deleted diagonal graphs')
    for k in (5,7,9):
        p,z=field(k);w=k-1;L=[2]*k;P=[2*s%k for s in range(k)]
        C=mask(k,L,P);D=k*(k-1)*(w-2)
        assert predicted(k,w,C,p,L,P)==D
        assert actual(k,w,C,p,z)==D
    print('PASS odd cycle direct critical matrices',3)
    # Affine obstruction, independently check bounded examples.
    bad=0
    for k in range(4,102,2):
        for a in range(k):
            L=[2]*k;P=[a*s%k for s in range(k)]
            assert any(graph(k,[s for s in range(k) if s!=missing],L,P)[1]!=2*k-2 for missing in range(k));bad+=1
    print('PASS even affine obstruction',bad,'masks')
    # Balanced counts at BOTH critical prefixes, all cyclic windows.
    checks=0
    for k in range(3,81):
        for w in range(3,k+1):
            D=k*(k-1)*(w-2)
            for q in {D//w,(D+w-1)//w}:
                T=k*(k-1)-q
                L=[(s+1)*T//k-s*T//k for s in range(k)]
                assert sum(L)==T and min(L)>=0 and max(L)<k
                for d in range(k):
                    E=(d+w)*T//k-d*T//k
                    assert E in {w*T//k,(w*T+k-1)//k}
                    assert (E>=2*k-2 if q==D//w else E<=2*k-2)
                    checks+=1
    print('PASS critical balanced cyclic-window arithmetic',checks)
if __name__=='__main__':main()
