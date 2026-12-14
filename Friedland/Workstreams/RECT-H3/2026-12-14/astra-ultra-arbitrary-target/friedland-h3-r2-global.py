"""RECT-H3: integer controls and exact triangular Gale replays; NumPy, run without -O.
The reduced matrices use actual independent rank-one pairs, not the special eigenchart.
"""
import numpy as np


def arithmetic(a,b):
    e=a-1
    S=a+b-2
    d=b-1
    D=S+d
    r=a*b-D
    k=(r*d+D-1)//D
    c=r-k
    assert b<c<(a-1)*(b-1)
    assert r==(a*b*c+S+c-1)//(S+c)
    f=r-2*k
    w=k-f
    q,rho=divmod(b-a,e)
    if a==4:
        assert f==1 and w>=(b-a+2)//3 and (b-a+2)//3+3<=b
    else:
        n=b-4-3*q
        assert f>=1 and w>=q*f and n>=0 and q+3<=b
        if rho:
            T=(2*(e-1)+2)//3
            delta=min(T,2*T-e+1)
            v=2*rho if q>=12 else (T*(rho-1))//delta+1
            assert T<=f and v<=w-q*f and T*(q+3)+2*v<=b and n>=T+2*v
            assert v*delta>T*(rho-1)
    return c,r,D,d,2,e,b-a,f,w,q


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


def audit(a,b,p):
    c,r,D,d,L,e,h,f,w,q = arithmetic(a,b)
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
    B = np.block([[Q @ ((M[0] if s==j//q else np.zeros_like(M[0]))
                          if j<q*f else np.einsum('i,idh->dh',draw(3),M)%p) % p
                   for s,M in enumerate(sources)] for j,Q in enumerate(receivers)])
    assert B.shape == (w*e,f*h) and kernel(B,p).shape[1] == 0
    return p, (a,b,c,r), B.shape, f*h


if __name__=='__main__':
    total=0
    for a in range(5,65):
        for q in (12,13,34,10**10):
            for rho in range(a-1):
                arithmetic(a,a+q*(a-1)+rho)
                total+=1
    print("integer checks",total)
    for p in (10007,10009):
        for a,b in ((5,18),(6,22),(5,55)):
            print(audit(a,b,p))

