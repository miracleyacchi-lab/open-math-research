"""Finite regression only: actual local conormal matrices and arithmetic."""
from math import ceil, gcd
import numpy as np
p = 1009


def cd(x, y):
    return (x+y-1)//y


def sizes(h, K):
    u = cd(K-2, K-h)
    G = u*h//(u+1)
    t = cd(K, G)
    return u*(t*h-K), 2+u*(K-h)


def rref(a, reduced=True):
    a = a.copy() % p
    pivot = []
    for j in range(a.shape[1]):
        i = len(pivot)
        if i == a.shape[0]:
            break
        inds = np.flatnonzero(a[i:, j])
        if len(inds) == 0:
            continue
        k = i + int(inds[0])
        a[[i,k]] = a[[k,i]]
        a[i,j:] = a[i,j:] * pow(int(a[i,j]), -1, p) % p
        lo = 0 if reduced else i+1
        f = a[lo:,j].copy()
        if reduced:
            f[i] = 0
        a[lo:,j:] = (a[lo:,j:] - f[:,None]*a[i,j:]) % p
        pivot.append(j)
    return a, pivot


def nullspace(a, h):
    rows, pivots = rref(np.array(a, dtype=np.int64).reshape(-1,h))
    free = [j for j in range(h) if j not in pivots]
    out = np.zeros((len(free),h), dtype=np.int64)
    for i,j in enumerate(free):
        out[i,j] = 1
        for k,l in enumerate(pivots):
            out[i,l] = -rows[k,j] % p
    return out


def case(A,B,h,K,seed):
    labels = np.array([[pow(i+1,j,p) for j in range(h)] for i in range(K)], dtype=np.int64)
    base = [(i,j,w) for i in range(A) for j in range(B) if i!=j or i>=K
            for w in nullspace([labels[k] for k in (i,j) if k<K],h)]
    M = h*A*B-K*(A+B+h-2)
    assert len(base)==M
    T=cd(M,h)
    if not M:
        print(f'A={A} B={B} h={h} K={K}: zero conormal')
        return
    i,j,w=map(np.array,zip(*base))
    rng=np.random.default_rng(seed)
    for attempt in range(6):
        x = rng.integers(0,p,(T,A))
        z = rng.integers(0,p,(T,B))
        ev = ((x[:,i]*z[:,j])[:,None,:]*w.T[None,:,:] % p).reshape(T*h,M)
        if len(rref(ev,reduced=False)[1])==M:
            break
    else:
        raise AssertionError((A,B,h,K,M))
    prev=len(rref(ev[:-h],reduced=False)[1])
    assert prev<M
    print(f'A={A} B={B} h={h} K={K} T={T} rank={M} at T; {prev} at T-1; seed={seed} attempt={attempt}')


def arithmetic():
    count=0
    for h in range(2,18):
        for K in range(h+1,4*h+1):
            A,B=sizes(h,K)
            if gcd(h,K)>1:
                continue
            a=next(a for a in range(K,K+K*h*(A+3)) if a>=max(A,cd(3*K,h)) and a%K==0 and a%h==1)
            b=next(b for b in range(max(a,B),max(a,B)+h) if b%h==1)
            L=a+b-2
            r=a*b-K*L//h
            c=r*h//K
            assert h*c>0 and r*h==K*c and r*(L+c)==a*b*c
            assert 4<=a<=b<c<(a-1)*(b-1)
            count+=1
    print('perfect-family arithmetic control count:',count)


if __name__=='__main__':
    for ix,(h,K,x,y) in enumerate(((2,3,0,0),(3,4,0,1),(3,5,1,1),
                                    (4,6,0,0),(5,8,1,0),(7,12,0,1))):
        A,B=sizes(h,K)
        case(A+x,B+y,h,K,612150+ix)
    arithmetic()
