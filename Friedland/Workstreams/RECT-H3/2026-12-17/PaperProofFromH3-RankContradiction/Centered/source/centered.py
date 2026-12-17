#!/usr/bin/env python3
"""One centered split per owner; exact integer tests. No random choices or matrix heuristics."""
from collections import Counter
from functools import lru_cache
import hashlib
from math import isqrt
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

@lru_cache(12000)
def packet(M,d,Ka,Kb,y):
    """Return primary, secondary sorted loads and the chosen (tail count, token mask)."""
    q=min(d,M-d-1)
    if q==d-1 and y%2:
        q-=1
    k=M-q
    assert 0<=q<=d and k>=d+1 and 0<=y<=M*d
    tokens=[(k+d-1-2*j,j) for j in range(d)]+[(d+q-1-2*j,k+j) for j in range(q)]
    assert sum(w for w,j in tokens)==M*d
    bits=0
    need=y
    if min(Ka,Kb)<=d:
        forced=[(w,j) for w,j in tokens if j in (0,k)]
        if Ka<=d:
            for w,j in forced:
                need-=w
                bits|=1<<j
        tokens=[(w,j) for w,j in tokens if j not in (0,k)]
    tokens.sort()
    reach=[1]
    for w,j in tokens:
        reach.append(reach[-1]|(reach[-1]<<w))
    assert need>=0 and (reach[-1]>>need)&1
    for i in reversed(range(len(tokens))):
        if not (reach[i]>>need)&1:
            w,j=tokens[i]
            need-=w
            bits|=1<<j
    assert need==0

    # Decode the genuine derivatives afresh: one count per evaluation.
    assert bits>=0 and bits>>M==0 and not ((bits>>d)&((1<<(k-d))-1))
    sec=[]
    for j in range(k):
        prior=(bits&((1<<min(j,d))-1)).bit_count()
        sec.append(prior+max(d-j,0)*((bits>>j)&1))
    for j in range(q):
        prior=((bits>>k)&((1<<j)-1)).bit_count()
        sec.append(prior+(d-j)*((bits>>(k+j))&1))
    assert len(sec)==M and min(sec)>=0 and max(sec)<=d and sum(sec)==y
    return (sorted(d+1-z for z in sec),sorted(1+z for z in sec),q,bits)

def check(a,b,t,H,C):
    M,K,d,e,X=graph(a,b,t)
    assert min(M)>0 and min(K)>0 and min(d)>0 and min(e)>0 and min(M)>=max(K)
    T=[j*m for j,m in zip(d,M)]
    sig=sum(T)-sum(X)
    assert sig>=0
    U=[];s=0
    for i in range(a):
        g=(i+2)%a
        s+=T[i]-X[g]-(g+1)*sig//a+g*sig//a
        U.append(s)
    assert s==0
    lam=(min(T[i]-U[i] for i in range(a))-min(U))//2
    Y=[x+lam for x in U]
    rec=[packet(M[i],d[i],K[(i+2)%a],K[(i+3)%a],Y[i]) for i in range(a)]
    for g in range(a):
        i,j=g-2,g-3
        A,B=rec[i][0],rec[j][1]
        assert len(A)==M[i] and len(B)==M[j]
        assert sum(A)+sum(B)-len(A)-len(B)==T[i]-Y[i]+Y[j]>=X[g]
        assert max(len(A),len(B))<=e[g]
        # Both lists increase. Pad zeros on the left; reverse the second.
        A=[0]*(e[g]-len(A))+A
        B=[0]*(e[g]-len(B))+B
        assert all(x+y<=K[g] for x,y in zip(A,reversed(B)))
    C['paired']+=1
    if min(K)<=max(d):
        C['including tight class']+=1
    H.update((f"{a},{b},{t},"+','.join(f"{q}:{mask}" for A,B,q,mask in rec)+'\n').encode('ascii'))

def main():
    H=hashlib.sha256()
    C=Counter()
    for a in range(25,48):
        packet.cache_clear()
        for b in range(a,4*a):
            L=a+b-2
            u=(isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
            assert u*(u+a+3)<=2*(a-7)*L<(u+1)*(u+a+4)
            for t in range(u+1,L-5):
                assert 5<=t and L+t<(a-1)*(b-1)
                E=a*b*L//(2*L+t)
                j=1
                while j+1<a and (j+1)*(L-j)<=E:
                    j+=1
                assert j*(L-j+1)<=E<(j+1)*(L-j)
                C['total']+=1
                if E<=j*L:
                    C['canonical']+=1
                else:
                    check(a,b,t,H,C)
    assert C['total']==C['canonical']+C['paired']
    print(dict(sorted(C.items())))
    print('SHA256(a,b,t,q0:mask0,... LF; paired only)',H.hexdigest())
if __name__=='__main__':
    main()
