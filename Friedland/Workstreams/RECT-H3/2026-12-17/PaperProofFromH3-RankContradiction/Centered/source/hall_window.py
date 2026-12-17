#!/usr/bin/env python3
"""Exact count-only certificates for HALL_WINDOW.md §1 and the canonical test."""
import hashlib
from math import isqrt
from collections import Counter
assert __debug__

def ceil(x,y):
    return (x+y-1)//y

def graph(a, b, t):
    L = a + b - 2
    c = L + t
    R = ceil(a * b * c, L + c)
    M = [(i + 1) * R // a - i * R // a for i in range(a)]
    K = [b - m for m in M]
    d = [M[i] + M[(i + 1) % a] - b for i in range(a)]
    e = [c - M[g] - M[g - 1] for g in range(a)]
    X = [K[g] * e[g] - R + M[g] + M[g - 1] for g in range(a)]
    return (M, K, d, e, X)



def hall_window(a,b,t):
 M,K,d,e,X=graph(a,b,t)
 S=[m*j for m,j in zip(M,d)];T=sum(S)
 extra=T-sum(max(x,0) for x in X)
 if extra<0 or min(d)<=0:return
 assert min(M)>0 and min(K)>0 and min(e)>0
 assert sum(M)==ceil(a*b*(a+b-2+t),2*(a+b-2)+t)
 if min(M)<max(K):return
 Z=[max(x,0)+(i+1)*extra//a-i*extra//a for i,x in enumerate(X)]
 assert sum(Z)==T and all(z>=max(0,x) for z,x in zip(Z,X))
 for h in (2,3):
    if any(m<(h-1)*(j+2) for m,j in zip(M,d)):continue
    if any(ceil(m,(m-h+1)//(j+1))>min(e) for m,j in zip(M,d)):continue
    for k in range(2,a-h+1):
        ok=True
        for g in range(a):
            J=[(g-k-i)%a for i in range(h)]
            if sum(M[j] for j in J)+Z[g]+(e[g]-1)*max(d[j] for j in J)>K[g]*e[g]:
                ok=False;break
        if not ok:continue
        for i in range(a):
            deficit=-sum(S[(i-j)%a] for j in range(1,h))
            for l in range(a-h):
                deficit+=Z[(i+k+l)%a]-S[(i+l)%a]
                if deficit>0:ok=False;break
            if not ok:break
        if ok:return h,k

def cutoff(a,b):
    L=a+b-2
    t=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
    assert t*(t+a+3)<=2*(a-7)*L<(t+1)*(t+a+4)
    assert 3*t>=b
    assert t>=isqrt(a*b) and t<L
    return t

def verify():
    pairs=0
    for a in range(48,187):
        for b in range(a,4*a):
            L=a+b-2
            t=cutoff(a,b)
            j=(isqrt(4*L-3)+1)//2
            assert 1<=j<a and j*(j-1)<L<=j*(j+1)
            assert a*b*L>=(2*L+t)*j*(L-j+1)
            pairs+=1
    print("canonical upper endpoints",pairs)
    C=Counter(); witness=hashlib.sha256()
    for a in range(25,48):
        for b in range(a,4*a):
            L=a+b-2
            for t in range(5,cutoff(a,b)+1):
                assert L+t<(a-1)*(b-1)
                E=a*b*L//(2*L+t)
                j=1
                while j+1<a and (j+1)*(L-j)<=E:j+=1
                assert j*(L-j+1)<=E<(j+1)*(L-j)
                if E<=j*L:
                    C['canonical']+=1
                    continue
                hk=hall_window(a,b,t)
                assert hk,(a,b,t)
                h,k=hk
                C['hall'+str(h)]+=1
                witness.update(f"{a},{b},{t},{h},{k}\n".encode('ascii'))
    print("triples",sum(C.values()),dict(sorted(C.items())))
    print("SHA256(a,b,t,h,k LF; Hall only)",witness.hexdigest())

if __name__=='__main__':verify()
