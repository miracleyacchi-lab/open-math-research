"""Exact controls for the many-source incidence test. Requires Python 3.10+ and NumPy.
Not a symbolic geometry checker. Run without -O. No user input, no network.
"""
from math import gcd
import numpy as np


def arithmetic(a, b, c, r, T, v, *, family=False):
    S = a+b-2
    assert 4 <= a <= b < c < (a-1)*(b-1)
    assert r == (a*b*c + S+c-1)//(S+c)
    D, k = a*b-r, r-c
    d = D-S
    L, e = divmod(D, d)
    h, u = d-e, min(a-3, b-d-1)
    f = r-k*L
    w = k-f
    C = d+u+1-T*L
    assert 2 <= d <= b-2 and 0 < e <= u and e > L
    assert we_ok(w, e, f, h, k, D, r, d)
    assert 1 <= T <= f and 1 <= v <= w and T*(L+1)+v*L <= b and C > 0
    if family:
        assert C >= v*L and gcd(d, D) == 1 and D > b and r*(S+c) == a*b*c
        assert c == r*S//D and r < (a-1)*(b-1)
        assert b%2 == c%2 == 1 and 2*(b*c-r) > b*(b+c-2)
        x = a//210
        assert v*(T*L-e+1)-T*(h-1) == 245*x*x-385*x > 0
    else:
        assert min(z*C+v*max(0,(T-z)*L-e+1) for z in range(T+1)) > T*(h-1)
    return D, d, L, e, h, f, w


def we_ok(w, e, f, h, k, D, r, d):
    return w*e-f*h == k*D-r*d >= 0


def kernel(A, p):
    M = A.copy() % p
    m, n = M.shape
    pivots = []
    for j in range(n):
        i = len(pivots)
        nz = np.flatnonzero(M[i:,j])
        if not len(nz):
            continue
        M[[i,i+nz[0]]] = M[[i+nz[0],i]]
        M[i] = M[i] * pow(int(M[i,j]), -1, p) % p
        other = np.flatnonzero(M[:,j])
        other = other[other != i]
        M[other,j:] = (M[other,j:] - M[other,j,None]*M[i,j:]) % p
        pivots.append(j)
    free = sorted(set(range(n)) - set(pivots))
    K = np.zeros((n,len(free)), dtype=np.int64)
    K[free] = np.eye(len(free), dtype=np.int64)
    K[pivots] = -M[:len(pivots),free] % p
    assert not (A @ K % p).any()
    return K


def audit(a, b, c, r, T, v, p):
    D, d, L, e, h, f, w = arithmetic(a,b,c,r,T,v)
    rng = np.random.default_rng(13647 + p + r)
    draw = lambda shape: rng.integers(0,p,size=shape,dtype=np.int64)
    X, Y = draw((r,a)), draw((r,b))
    # Kill the actual r scalar evaluations, not arbitrary normal planes.
    V = kernel((X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%p, p)
    assert V.shape == (a*b,D)
    V = V.reshape(a,b,D)
    K = []
    for x,y in zip(X,Y):
        A = np.vstack((np.einsum('a,abd->bd',x,V),np.einsum('b,abd->ad',y,V))) % p
        Ki = kernel(A,p)
        assert Ki.shape == (D,d)
        K.append(Ki)
    # Solve actual source relations; quotient out the actual receiver sums.
    sources, receivers = [], []
    for s in range(f):
        blocks = K[s*(L+1):(s+1)*(L+1)]
        U = kernel(np.hstack(blocks),p)
        assert U.shape == ((L+1)*d,h)
        sources.append(np.stack([B @ R % p for B,R in zip(blocks,np.vsplit(U,L+1))]))
    for j in range(w):
        i = f*(L+1)+j*L
        Q = kernel(np.hstack(K[i:i+L]).T,p).T
        assert Q.shape == (e,D)
        receivers.append(Q)
    assert i+L == r
    # Integer range in these small tests is far below int64 limits.
    B = np.block([[Q @ (np.einsum('i,idh->dh',draw(L+1),M)%p) % p
                   for M in sources] for Q in receivers])
    assert B.shape == (w*e,f*h) and kernel(B,p).shape[1] == 0
    return p, (a,b,c,r), B.shape, f*h


if __name__ == '__main__':
    ts = list(range(3,404,2)) + [10**20+1,10**50+7]
    for t in ts:
        x = t*t
        m = 138*x-1
        arithmetic(210*x,805*x,m*(1015*x-2),m*1225*x,56*x,21*x,family=True)
    print("perfect arithmetic controls",len(ts))
    for p in [10007,10009]:
        for data in [(7,11,40,55,2,1),(9,15,77,105,3,1),
                     (8,20,100,127,2,1),(11,19,126,171,3,2),(9,28,161,207,2,3)]:
            print(audit(*data,p))

