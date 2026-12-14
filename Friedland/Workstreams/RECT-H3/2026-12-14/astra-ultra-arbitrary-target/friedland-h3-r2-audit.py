"""Exact integer modular certificate for the initial disjoint-obstruction format.
Only numpy is required; every matrix operation is over integers, not float.
All matrix entries before multiplication are reduced mod p; inner dimension
never exceeds 560, and even the unreduced sums fit signed int64.
"""
import hashlib
from math import isqrt
import numpy as np

p = 65521
assert all(p % i for i in range(2, isqrt(p)+1))
a, b, c, k, n = 34, 46, 32, 14, 455
d, y = a*b-n-k*(a+b-2), n-k*c
assert (d,y)==(17,7)
assert (a*b*c+a+b+c-3)//(a+b+c-2)==n

def mul(A,B):
    return (A @ B) % p

def solve(A,B):
    """Solve A X = B by invertible leading blocks; fail on zero pivot."""
    size = len(A)
    if size==1:
        return (pow(int(A[0,0]), -1, p)*B) % p
    h = size//2
    E = solve(A[:h,:h], np.concatenate((A[:h,h:],B[:h]),axis=1))
    F, G = E[:,:size-h], E[:,size-h:]
    C = A[h:,:h]
    S = (A[h:,h:] - mul(C,F)) % p
    R = (B[h:] - mul(C,G)) % p
    Y = solve(S,R)
    return np.concatenate(((G - mul(F,Y)) % p,Y),axis=0)

def eye(n):
    return np.eye(n,dtype=np.int64)

def frame(X,own,donor):
    n0 = X.shape[1]
    Q = np.concatenate((X[own],X[donor],eye(n0)[2*k:]),axis=0)
    I = solve(Q,eye(n0))
    assert np.array_equal(mul(Q,I),eye(n0))
    return mul(X,I),I

def data(tag,rows,cols):
    bits=hashlib.shake_256(('H3-short-'+str(SEED)+'-'+tag).encode()).digest(2*rows*cols)
    return np.frombuffer(bits,dtype='<u2').astype(np.int64).reshape(rows,cols)%p

def certificate():
    X,Y,Z=data('X',n,a),data('Y',n,b),data('Z',y,c)
    blocks=[]
    for i in range(c):
        def ids(j):
            return np.arange(j*k,(j+1)*k)
        own,donor=ids(i),ids((i-1)%c)
        xx,P=frame(X,own,donor)
        yy,Q=frame(Y,own,donor)
        u,v=np.where(np.fromfunction(lambda s,t: (s>=k)|(t>=k),(a-k,b-k)))
        u,v=u+k,v+k
        allrows=(xx[:,u]*yy[:,v])%p
        D=np.delete(allrows,np.r_[own,donor],axis=0)
        h=len(D)
        assert D.shape==(427,444)
        K=np.concatenate((solve(D[:,:h],(-D[:,h:])%p),eye(d)),axis=0)
        assert not np.any(mul(allrows,K))
        F=np.zeros((d,a,b),dtype=np.int64)
        F[:,u,v]=K.T
        H=mul(mul(P,F),Q.T)
        assert not np.any(mul(X[own],H))
        assert not np.any(mul(H,Y[own].T))
        assert not np.any(mul(mul(X[donor],H),Y[donor].T))
        assert not np.any((mul(X,H)*Y).sum(axis=2)%p)
        cols=[]
        for t in range(y):
            R=np.concatenate((mul(H,Y[k*c+t]),mul(X[k*c+t],H)),axis=1)
            cols.append((Z[t,i]*R.T)%p)
        blocks.append(np.concatenate(cols,axis=0))
    T=np.concatenate(blocks,axis=1)
    assert T.shape==(560,544)
    # Drop one redundant coordinate in each of the two arms per output.
    keep=[j for j in range(len(T)) if j%(a+b) not in (0,a)]
    A=T[keep[:c*d]]
    R=solve(A,eye(c*d))
    assert np.array_equal(mul(A,R),eye(c*d))
    print('PASS mod',p,'seed',SEED,'groups',c,'pair rank',h,'output rank',len(A))
    print('minor SHA256',hashlib.sha256(A.astype('<u2').tobytes()).hexdigest())

if __name__=='__main__':
    SEED=1
    certificate()

