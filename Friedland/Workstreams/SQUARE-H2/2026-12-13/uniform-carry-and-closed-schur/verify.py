#!/usr/bin/env python3
"""Exact arithmetic reproducer for uniform carry gates and the two-endpoint Schur formula."""
from itertools import product

def rank(a,m):
    D=a+2*m-2
    return (a*m*m+D-1)//D

def packed(S,G):
    assert S%2==0
    if G==4:
        rs=[[],[2],[2,2],[3],[2,3],[2,2,3]]
        return [4]*(S//12)+rs[(S%12)//2]
    rs=[[],[2],[2,2],[3],[2,3],[2,2,3],[4],[2,4],[2,2,4],[3,4]]
    return [5]*(S//20)+rs[(S%20)//2]

def fixed(a,m):
    G=4 if m>=2*a else 5
    H=2*G-2
    r=rank(a,m);v=m*m-r;L=2*m-2;sig=r*L-a*v;eps=(a*v)%2
    assert 0<=sig<a+L and sig%2==eps
    b=[0]+list(range(3 if a%2 else 2,a,2))+[a]
    N=[0]+[j*v//L for j in b[1:-1]]+[r]
    S=[0]+[j*v-n*L+eps for j,n in zip(b[1:-1],N[1:-1])]+[0]
    cs=[0]+[eps]*(len(b)-2)+[sig]
    B=[sum(packed(z,G)) for z in S]
    ks=[N[i+1]-N[i] for i in range(len(b)-1)]
    for i,k in enumerate(ks):
        d=b[i+1]-b[i];r0=r-B[i+1];u=m-k;E=r0-k
        assert B[i]<=k and B[i+1]<=m and r0>=k
        assert d*v-k*L+S[i]==S[i+1]+cs[i]-cs[i+1]
        assert d*v+S[i]<=k*L+S[i+1]
        assert S[i+1]==sum(g*(g-1) for g in packed(S[i+1],G))
        if d==3:
            h=2*G
            assert m<=k and 2*k<=3*m-2 and r0>=3*m+2 and r0>=4*m-4 and h<m
            assert 3*(r0-m)>=max(h*(2*m-h)+4,h*(2*m-2-h)+2*m-2)
        else:
            assert 2<=k<m and E>=(u+G)**2-G
            assert H<=min(k,2*u) and k-H>=2*G-1
            assert E>=H*(m+u)-(3*H*H+3)//4
    return len(ks)

def anchors(a):
    return [m for m in range(a,(a*(a-2)**2-(a-2))//2+2)
            if m<a+2 or rank(a,m)<rank(a,m-2)+a]

def old(k,u,G,H,full=False):
    best=0
    for c in range(min(k,H)+1):
        if G==1 and c:
            continue
        n=k-c
        for x in range(min(n,u,H-c)+1):
            for y in range(min(n,u,H-c-x)+1):
                zm=min(u-x,u-y,H-c-x-y)
                for z in (range(zm+1) if full else (zm,)):
                    best=max(best,(2*G-1)*c+2*c*u+x*(n+u-x)+y*(n+u-y)+u*(x+y)-x*y+z*(2*u-x-y-z))
    return best

def at(k,u,G,H,c):
    n=k-c;t=min(H-c,2*u)
    return (2*G-1)*c+2*c*u+(t*(n+2*u)-(3*t*t+3)//4 if t<=2*n else 2*(n+u)*t-t*t-n*n)

def fast(k,u,G,H):
    assert 1<=G and 0<=H<=k+u
    return at(k,u,G,H,0) if G==1 else max(at(k,u,G,H,max(0,H-2*u)),at(k,u,G,H,min(k,H)))

def main():
    far=[(a,m) for a in (21,23,25) for m in anchors(a) if m>=2*a]
    odd=[(a,m) for a in (33,35,37) for m in range(a,2*a)]
    even=[(a,m) for a in (32,34,36,38) for m in range(a,2*a)]
    assert list(map(len,[far,odd,even]))==[140,105,140]
    for xs in (far,odd,even):
        print("REPLACED",len(xs),"BLOCKS",sum(fixed(a,m) for a,m in xs),flush=True)
    checked=0
    for a in range(21,121):
        for m in range(a if a>=32 else 2*a,4*a+1):
            fixed(a,m);checked+=1
    assert checked==20964
    print("UNIFORM",checked,flush=True)
    for bound,full,count in ((25,False,105456),(10,True,7986)):
        checked=0
        for k,u in product(range(bound+1),repeat=2):
            for H in range(k+u+1):
                for G in range(1,7):
                    assert old(k,u,G,H,full)==fast(k,u,G,H)
                    checked+=1
        assert checked==count
        print("SCHUR",checked,"FULL" if full else "OPTIMIZED_Z",flush=True)
    print("ARITHMETIC_ONLY; not Lean or official acceptance")

if __name__=="__main__":
    main()
