import itertools as it
import numpy as np

def rref(M,p):
    A=np.asarray(M,dtype=np.int64).copy()%p
    r=0; piv=[]
    for j in range(A.shape[1]):
        ix=np.flatnonzero(A[r:,j]);
        if not len(ix): continue
        k=r+int(ix[0]); A[[r,k]]=A[[k,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
        inds=np.flatnonzero(A[:,j]); inds=inds[inds!=r]
        for block in np.array_split(inds,max(1,(len(inds)+127)//128)):
            A[block,j:]=(A[block,j:]-A[block,j,None]*A[r,None,j:])%p
        piv.append(j); r+=1
        if r==len(A):break
    return A,piv

def null(M,p):
    A,J=rref(M,p); K=[i for i in range(A.shape[1]) if i not in set(J)]
    N=np.zeros((A.shape[1],len(K)),dtype=np.int64)
    N[K,range(len(K))]=1
    N[J,:]=-A[:len(J),K]%p
    assert not np.any((M@N)%p)
    return N

def rank(M,p):return len(rref(M,p)[1])


def run(G,p,seed=20261208,direct=False):
    m=3*(G+1);a=m-1;r=m*m//3;gs=[3]*G+[2];ts=[m+1]*G+[2*m//3]
    assert sum(ts)+1==r and a*m*m==r*(a+2*m-2)
    rng=np.random.default_rng(seed);Y=rng.integers(0,p,(r,m),dtype=np.int64);Z=rng.integers(0,p,(r,m),dtype=np.int64)
    N=null((Y[:,:,None]*Z[:,None,:]).reshape(r,m*m)%p,p);H=N.shape[1];assert H==m*m-r
    NN=N.reshape(m,m,H);yy=np.einsum('ij,jkh->ikh',Y,NN)%p;zz=np.einsum('ij,kjh->ikh',Z,NN)%p
    B=np.concatenate([zz[-1],yy[-1]],axis=0);assert rank(B,p)==2*m-2
    off=start=0; images=[];special=[];limits=[];XX=np.zeros((r,a),dtype=np.int64);UU=XX.copy();extra=[]
    for g,(d,t) in enumerate(zip(gs,ts)):
        X=rng.integers(0,p,(t,d),dtype=np.int64);U=rng.integers(0,p,d,dtype=np.int64);M=rng.integers(0,p,d,dtype=np.int64)
        if g<G:X[1]=X[0];assert rank(np.stack([X[0],U]),p)==2;UU[off+1,start:start+d]=U
        XX[off:off+t,start:start+d]=X;XX[-1,start:start+d]=M
        def rows(X):return np.vstack([(X[j,:,None,None]*v[None,:,:]).transpose(1,0,2).reshape(m,d*H) for j in range(t) for v in [zz[off+j],yy[off+j]]])%p
        C=rows(X);K=null(C,p);n=K.shape[1];quota=d*H-t*(2*m-2);assert n==quota+(2 if g<G else 0),(G,p,g,n,quota)
        special.append(n)
        if g<G:
            v=np.stack([Y[off]@zz[off+1],Y[off+1]@zz[off]])%p
            J=(U[None,:,None]*v[:,None,:]).reshape(2,d*H)%p
            T=null(J@K%p,p);assert T.shape[1]==quota;L=K@T%p
            X1=X.copy();X1[1]=(X1[1]+U)%p;C1=rows(X1)
            R1=Y[off]@C1[2*m:3*m]-Z[off+1]@C1[m:2*m]
            R2=Z[off]@C1[3*m:4*m]-Y[off+1]@C1[:m]
            assert np.array_equal(np.stack([R1,R2])%p,J)
            for i,j in [(off,off+1),(off+1,off)]:extra.append(np.einsum('i,j,k->ijk',UU[j]-UU[i],Y[i],Z[j]).reshape(-1)%p)
        else:L=K
        assert not np.any(C@L%p);limits.append(L.shape[1]);images.append(B@np.einsum('i,ihn->hn',M,L.reshape(d,H,L.shape[1]))%p)
        off+=t;start+=d
    A=np.concatenate(images,axis=1);assert rank(A,p)==sum(limits)==2*m-2
    print(f'p={p} G={G} format={a}x{m}x{m} r={r} special={special} limits={limits} jet={rank(A,p)}/{2*m-2} exact cross rows={2*G}',flush=True)
    if direct:
        def tangent(X):
            Q=[]
            for i in range(r):
                Q.extend((np.eye(a,dtype=np.int64)[:,:,None,None]*Y[i][None,None,:,None]*Z[i][None,None,None,:]).reshape(a,-1))
                Q.extend((X[i][None,:,None,None]*np.eye(m,dtype=np.int64)[:,None,:,None]*Z[i][None,None,None,:]).reshape(m,-1))
                Q.extend((X[i][None,:,None,None]*Y[i][None,None,:,None]*np.eye(m,dtype=np.int64)[:,None,None,:]).reshape(m,-1))
            return np.asarray(Q,dtype=np.int64)%p
        T0=tangent(XX);T1=tangent((XX+UU)%p);n=a*m*m
        assert rank(T0,p)==n-2*G;assert rank(np.vstack([T0,extra]),p)==n;assert rank(T1,p)==n
        print(f'direct p={p} G={G} no quotient: special={n-2*G}/{n}, jet={n}/{n}, tau1={n}/{n}',flush=True)

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--groups',nargs='+',type=int,default=[1,3,5]);ap.add_argument('--primes',nargs='+',type=int,default=[1009,1013]);ap.add_argument('--direct',action='store_true');a=ap.parse_args()
    for p in a.primes:
        for G in a.groups:run(G,p,direct=a.direct)
