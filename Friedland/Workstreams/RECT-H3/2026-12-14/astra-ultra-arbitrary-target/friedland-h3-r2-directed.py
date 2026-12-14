"""Small literal finite-field ranks for the H3 two-hole argument.
Uses NumPy only. Regression, not a proof premise. Run without -O."""
import numpy as np


def reduce_matrix(A, p):
    A = A.copy() % p
    used = []
    for j in range(A.shape[1]):
        i = len(used)
        nz = np.flatnonzero(A[i:,j])
        if not nz.size:
            continue
        A[[i,i+nz[0]]] = A[[i+nz[0],i]]
        A[i] = A[i] * pow(int(A[i,j]),-1,p) % p
        other = np.flatnonzero(A[:,j])
        other = other[other!=i]
        A[other,j:] = (A[other,j:] - A[other,j,None]*A[i,j:]) % p
        used.append(j)
    return used, A


def null(A, p):
    piv, R = reduce_matrix(A, p)
    free = [j for j in range(A.shape[1]) if j not in piv]
    N = np.eye(A.shape[1], dtype=np.int64)[:,free]
    N[piv] = -R[:len(piv),free] % p
    assert not np.any(A@N % p)
    return N


def sample(n, s, p):
    m, d = n//2,n-2
    assert n==2*m+1 and 0<s<d
    w = next(a for a in range(2,p) if pow(a,n,p)==1 and all(pow(a,i,p)!=1 for i in range(1,n)))
    K = [i for i in range(n) if i not in (0,n-2)]
    z = np.array([[pow(w,i*k,p) for k in K] for i in range(n)],dtype=np.int64)
    Fourier = np.array([[pow(w,-i*k,p)*pow(n,-1,p)%p for i in range(n)] for k in range(n)],dtype=np.int64)
    delta = (-s*n)%d
    assert 1<=delta<=4
    obs = [1,n-3,n-4,2][:delta]
    J = [j for j,k in enumerate(K) if k not in obs]
    last, _ = reduce_matrix(z[:,J].T,p)
    assert len(last)==d-delta
    # degree s at every marked position, full supports of size d elsewhere
    order = last+[j for j in range(n) if j not in last]
    seq = (order*s)[len(last):]
    sets = [seq[i:i+d] for i in range(0,len(seq),d)]+[last]
    l = len(sets)
    U = np.array([[pow(i+1,j,p) for i in range(l)] for j in range(s)],dtype=np.int64)
    rng = np.random.default_rng(20261214+n+s)
    while True:
        V = rng.integers(1,p,(n,n),dtype=np.int64)
        for i,support in enumerate(sets):
            V[[j for j in range(n) if j not in support],i] = 0
        if len(reduce_matrix(V,p)[0])==n and np.all(Fourier@V[:,l-1]%p):
            break
    dual = reduce_matrix(np.hstack((V,np.eye(n,dtype=np.int64))),p)[1][:,n:]
    assert not np.any((dual@V-np.eye(n,dtype=np.int64))%p)
    core = {(i,j):null(z[[i,j]],p) for i in range(n) for j in range(n) if i!=j}
    strip = {(i,j):null(z[[i]],p) for i in range(n) for j in range(n,n+s)}
    support = {((r-a)%n,(r+a)%n) for r in range(n) for a in (-1,0,1)}
    support |= {((-a)%n,a%n) for a in (-m,m)}
    pos = [(i,j) for i in range(n) for j in range(n) if (i,j) not in support]
    # First rank-one perturbation: shifted arms.
    shift = {((m-1)%n,m): (m-2,m), (m,(m-1)%n):(m,m-2)}
    assert set(shift)<=set(pos)
    def matrix(eps, eta, arrows):
        arms = []
        for i,j in pos:
            x,y = Fourier[i].copy(),np.r_[Fourier[j],np.zeros(s,dtype=np.int64)]
            if (i,j) in shift:
                u,v = shift[i,j]
                if i!=u: x += eps*Fourier[u]
                if j!=v: y[:n] += eps*Fourier[v]
            if (i,j) in arrows: y[n] += eta
            arms.append((x%p,y%p))
        for i in range(n):
            P = null(U[:,[i]].T,p) if i<l else np.eye(s,dtype=np.int64)
            for v in P.T:
                arms.append((dual[i],np.r_[np.zeros(n,dtype=np.int64),v]))
        X,Y = (np.stack(a) for a in zip(*arms))
        mats = []
        for (i,j),N in (core|strip).items():
            mats.append(((X[:,i]*Y[:,j]%p)[:,None,None]*N[None,:,:]%p).reshape(len(arms)*d,-1))
        return np.hstack(mats)
    def defect(M): return M.shape[1]-len(reduce_matrix(M,p)[0])
    A = matrix(0,0,{})
    assert defect(A)==delta+2 and defect(matrix(1,0,{}))==delta
    # Both signs are in the full family of arm variables. Use one sampled linear combination.
    arrows = {((r-a)%n,(r+a)%n) for r in (-1,m+1,1,m-1) for a in (-m,m)}
    assert arrows<=set(pos)
    B = matrix(1,0,{})
    R = matrix(1,1,arrows)
    for k,pos0 in enumerate(pos):
        if pos0 in arrows:
            sl = slice(k*d,(k+1)*d)
            B[sl] = (B[sl]+int(rng.integers(1,p))*(R[sl]-B[sl]))%p
    assert defect(B)==0
    print('d',d,'n',n,'extra columns',s,'p',p,'shape',A.shape,'defects',delta+2,delta,0)


if __name__=='__main__':
    for n,p in [(7,1009),(9,1009),(11,331)]:
        d=n-2
        for s in range(1,d):
            if 1<=(-s*n)%d<=4:
                sample(n,s,p)

