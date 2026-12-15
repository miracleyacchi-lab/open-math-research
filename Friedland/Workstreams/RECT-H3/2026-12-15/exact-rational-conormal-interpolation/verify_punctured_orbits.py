"""Finite-field regressions for PUNCTURED_ORBITS.md. Python 3 + NumPy.
Checks the actual rank-one evaluation pairs (not arbitrary hyperplane maps)
directly for the first three sizes; checks reduced maps through d=23.
These tests are not premises of the paper proof.
"""
from math import isqrt
import numpy as np

rng=np.random.default_rng(20261215)
def rr(M):
    R=M.copy()%P; m,n=R.shape; piv=[]
    for j in range(n):
        i=len(piv)
        ix=np.flatnonzero(R[i:,j])
        if not len(ix):continue
        r=i+ix[0]; R[[r,i]]=R[[i,r]]
        R[i]=R[i]*pow(int(R[i,j]),-1,P)%P
        ix=np.flatnonzero(R[:,j]); ix=ix[ix!=i]
        R[ix]=(R[ix]-R[ix,j,None]*R[i])%P
        piv.append(j)
        if len(piv)==m:break
    return R,piv
def rank(M):return len(rr(M)[1])
def null(M):
    R,piv=rr(M); n=R.shape[1]; free=[i for i in range(n) if i not in piv]
    M=np.eye(n,dtype=np.int64)[free]
    M[:,piv]=-R[:len(piv),free].T%P
    return M
def rand(*shape):return rng.integers(1,P,shape,dtype=np.int64)
def prime(n):return all(n%i for i in range(2,isqrt(n)+1))
def trial(d,literal=False):
    global P
    q=(d+1)//2; K=3*q-1
    P=next(t*K+1 for t in range(100003//K+1,300000//K) if prime(t*K+1))
    for a in range(2,1000):
        w=pow(a,(P-1)//K,P)
        if all(pow(w,j,P)!=1 for j in range(1,K)):break
    assert pow(w,K,P)==1 and all(pow(w,j,P)!=1 for j in range(1,K))
    V=rand(K,3); V[0,:]=0; L=rand(K,d); x=rand(K); y=rand(K)
    if rank(L[:d])!=d:return False
    alpha=[]; beta=[]
    for z in range(1,K):
        eq=np.array([np.outer(L[i],V[j]).ravel()%P for j in range(1,K) for i in [j,(j-z)%K]])
        U=null(eq)
        if U.shape!=(1,3*d):return False
        U=U.reshape(d,3)
        if rank(L[[0,-z]]@U%P)!=2:return False
        Y=U@V.T%P@((y*np.roll(x,z))%P)%P
        first,second=L[[0,-z]]@Y%P
        if first==0:return False
        alpha.append((first*L[-z]-second*L[0])%P)
        beta.append((1+pow(w,-z,P))%P)
    A=np.array(alpha); B=np.array(beta)[:,None]*A%P
    if rank(A)!=d or rank(np.column_stack((A,B)))!=K-1:return False
    R,piv=rr(np.column_stack((L[:d],np.eye(d,dtype=np.int64))))
    dual=R[:,d:]
    _,jumps=rr(np.column_stack((A,B@dual%P)))
    J=[i for i in range(d) if i+d not in jumps]
    Jc=[i for i in range(K) if i not in J]
    if len(J)!=q or rank(L[Jc])!=d:return False
    tw=np.array([[pow(w,i*l,P) for i in range(K)] for l in range(K)],dtype=np.int64)
    if (tw[2,J]@y[J])%P==0:return False
    t0=(K-3)*(K-1)-1
    report=f"d={d} K={K} GF({P}) offsets={K-1} ranks={rank(A)},{rank(np.column_stack((A,B)))}"
    if literal:
        # Generate actual rank-one pairs in (K+1) by K.
        pairs=[]
        for yy in null(V[1:].T):
            for l in range(1,K):
                pairs.append((np.r_[tw[-l],0],tw[l]*np.r_[0,yy]%P))
        for l in range(2,K):
            pairs.append((np.r_[tw[-l]*x%P,int(l==2)],tw[l]*y%P))
        assert len(pairs)==t0
        for block in (J,Jc):
            for j in block[1:]:
                yy=np.zeros(K,dtype=np.int64); yy[j]=1; yy[block[0]]=-1
                pairs.append((np.r_[np.zeros(K,dtype=np.int64),1],yy))
        assert len(pairs)==t0+K-2
        X,Y=map(np.array,zip(*pairs))
        M=[]
        for i in range(K+1):
            for j in range(K):
                if i==j:continue
                ker=null(L[[i,j]] if i<K else L[[j]])
                assert len(ker)==d-2+int(i==K)
                M.append(np.kron((X[:,i]*Y[:,j]%P)[:,None],ker.T)%P)
        M=np.hstack(M)
        tcore=K*(K-1)*(d-2)
        r0=rank(M[:t0*d,:tcore]); r1=rank(M)
        if r0!=tcore or r1!=len(M) or M.shape[1]!=len(M):return False
        report+=f" direct core={r0}/{tcore} core+row={r1}/{len(M)}"
    print(report)
    return True
for d in range(5,24,2):
    assert any(trial(d,d<=9) for _ in range(5))
count=0
for d in range(5,1004,2):
    for u in range(200):
        a=(3*d+1)//2;b=a+1+u*d;g=b-3-u;c=d*g;r=a*g
        assert 4<=a<=b<c<(a-1)*(b-1)
        assert r*(a+b+c-2)==a*b*c and a*(a+b-2)==d*(a*b-r)
        count+=1
print(f"Perfect-family arithmetic: {count} checks")
