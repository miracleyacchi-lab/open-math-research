"""A=5 finite certificates. Exact arithmetic. Use NumPy with assertions enabled.
Reuses the existing SECOND chain and blocked compressed Gale replay.
"""
def ceildiv(x,y):
    return (x+y-1)//y


import numpy as np
P=1009
def null(A):
    A=np.array(A,dtype=np.int64,copy=True)
    m,n=A.shape
    piv=[]
    for j in range(n):
        i=len(piv)
        if i==m:break
        nz=np.flatnonzero(A[i:,j])
        if not nz.size:continue
        h=i+nz[0]
        if i!=h:A[[h,i]]=A[[i,h]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,P)%P
        A[i+1:,j+1:] -= A[i+1:,j,None]*A[i,None,j+1:]
        A[i+1:,j+1:] %= P
        A[i+1:,j]=0
        piv.append(j)
    free=sorted(set(range(n))-set(piv))
    N=np.zeros((n,len(free)),dtype=np.int64)
    N[free]=np.eye(len(free),dtype=np.int64)
    for i in range(len(piv)-1,-1,-1):
        j=piv[i]
        N[j]=(-A[i,j+1:]@N[j+1:])%P
    return N
def chain(a,b,c,seed):
    L=a+b-2
    r=ceildiv(a*b*c,L+c)
    E=a*b-r
    f=E-L
    assert 0<f<L and c*f<=(r-c)*L
    rng=np.random.Generator(np.random.PCG64(seed))
    X=rng.integers(0,P,size=(r,a),dtype=np.int64)
    Y=rng.integers(0,P,size=(r,b),dtype=np.int64)
    pairs=(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)
    N=null(pairs)
    if N.shape[1]!=E:return -1
    assert not np.any((pairs@N)%P)
    W=N.reshape(a,b,E)
    def C(i):
        return np.concatenate((np.einsum('ijk,j->ik',W,Y[i]),np.einsum('ijk,i->jk',W,X[i])),axis=0)%P
    carry=None
    for j in range(ceildiv(c*f,L)):
        left=j*L
        right=min(c*f,left+L)
        src=[]
        if carry is not None:
            src.append(carry)
        for i in range(ceildiv(left,f),ceildiv(right,f)):
            V=C(i)
            K=null(V)
            if K.shape[1]!=f:return -2
            assert not np.any((V@K)%P)
            src.append(K)
        M=(C(c+j)@np.concatenate(src,axis=1))%P
        B=null(M)
        if right%f==0:
            if B.shape[1]:return j
            carry=None
        else:
            if B.shape[1]!=f-right%f or null(B[-f:]).shape[1]:return j
            carry=src[-1]@B[-f:]%P
    assert carry is None
    return None

"""Exact integer blocked elimination. Float64 only transports integers
bounded by 256*(P-1)^2, far below 2**53. No numerical rank tolerance."""
import numpy as np
P=1009
def red(x):
    x -= P*np.floor(x/P)
    return x
def exact_rank_block(A,panel=48):
    assert 1<=panel<=256
    A=np.asarray(A,dtype=np.float64).copy()
    red(A)
    m,n=A.shape
    r=0
    for left in range(0,n,panel):
        right=min(n,left+panel)
        beg=r
        L=np.zeros((m-r,right-left),dtype=np.float64)
        for j in range(left,right):
            choices=np.flatnonzero(A[r:,j])
            if not choices.size: continue
            i=r+int(choices[0])
            if i!=r:
                A[[r,i],:]=A[[i,r],:]
                L[[r-beg,i-beg],:]=L[[i-beg,r-beg],:]
            inv=pow(int(A[r,j]),P-2,P)
            amount=r-beg
            if amount and right<n:
                A[r,right:]-=L[amount,:amount]@A[beg:r,right:]
            A[r,j:right] *= inv
            red(A[r,j:right])
            if right<n:
                # Reduce before multiplying by the inverse; bounded integers.
                red(A[r,right:])
                A[r,right:] *= inv
                red(A[r,right:])
            factors=A[r+1:,j].copy()
            L[amount+1:,amount]=factors
            if j+1<right:
                A[r+1:,j+1:right]-=factors[:,None]*A[r,j+1:right][None,:]
                red(A[r+1:,j+1:right])
            A[r+1:,j]=0
            r+=1
            if r==m: return r
        if right<n and r>beg:
            A[r:,right:]-=L[r-beg:,:r-beg]@A[beg:r,right:]
            red(A[r:,right:])
    return r
def cert(a,b,c,seed):
    L=a+b-2; R=ceildiv(a*b*c,L+c); E=a*b-R
    rng=np.random.default_rng(seed)
    X=rng.integers(0,P,size=(R,a),dtype=np.int64)
    Y=rng.integers(0,P,size=(R,b),dtype=np.int64)
    ZZ=rng.integers(0,P,size=(R-c,c),dtype=np.int64)
    N=null((X[:,:,None]*Y[:,None,:]).reshape(R,a*b))
    if N.shape[1]!=E:return False,0,0
    W=N.reshape(a,b,E)
    C=[np.concatenate((np.einsum('ijk,j->ik',W,Y[i]),np.einsum('ijk,i->jk',W,X[i])),axis=0)%P for i in range(R)]
    Ks=[null(C[i]) for i in range(c)]
    assert all(Ks[i].shape[1]==E-L for i in range(c))
    assert all(not np.any((C[i]@Ks[i])%P) for i in range(c))
    G=np.concatenate([np.concatenate([((C[j]@Ks[i])*ZZ[j-c,i])%P for i in range(c)],axis=1) for j in range(c,R)],axis=0)
    found=exact_rank_block(G)
    return found==G.shape[1],found,G.shape[1]

def replay(rows):
    total=0
    for a,b,c,r,E in rows:
        L=a+b-2; f=E-L
        assert r==ceildiv(a*b*c,L+c) and E==a*b-r
        if f<L:
            for seed in range(1,100):
                if chain(a,b,c,seed) is None:
                    break
            else:raise AssertionError((a,b,c))
            print('chain',a,b,c,seed,c*f,flush=True)
        else:
            for seed in range(1,100):
                ok,got,need=cert(a,b,c,seed)
                if ok:break
            else:raise AssertionError((a,b,c))
            assert got==need==c*f
            print('dense',a,b,c,seed,c*f,flush=True)
        total+=c*f
    print('PASS',len(rows),'total',total,flush=True)

if __name__=='__main__':
    from pathlib import Path
    lines=Path(__file__).with_name("a5-ranks.tsv").read_text().splitlines()
    replay([list(map(int,line.split())) for line in lines[1:]])
