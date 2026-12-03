import numpy as np
from math import gcd
from collections import Counter
from itertools import permutations
import json, sys


def ceildiv(a,b):return -(-a//b)
def expected(a,b,c):return ceildiv(a*b*c,a+b+c-2)

def weights(a,b,c,r,method='spread'):
    if not max(a,b,c)<=r<=a*b: raise ValueError((a,b,c,r))
    if method=='mixed':
        return [i*b%r for i in range(a)],list(range(b)),[i*r//c for i in range(c)]
    g=gcd(a,r); A=a//g; R=r//g
    # A=1,R=1 possible; inverse modulo 1 returns 0 in Python.
    inv=pow(A,-1,R) if R>1 else 0
    counts=Counter(); G=[]
    for i in range(c):
        v=(inv*(i*R//c))%R
        G.append(v+R*counts[v]);counts[v]+=1
    assert len(set(G))==c and max(G)<r
    return [i*r//a for i in range(a)],list(range(b)),G

def blocks(a,b,c,r,method='spread'):
    alpha,beta,gamma=weights(a,b,c,r,method)
    triples=[[] for t in range(r)]
    for i,x in enumerate(alpha):
        for j,y in enumerate(beta):
            for k,z in enumerate(gamma):triples[(x+y+z)%r].append((i,j,k))
    out=[]
    for T in triples:
        M=np.zeros((a+b+c,len(T)),dtype=np.int64)
        for k,(i,j,l) in enumerate(T): M[[i,a+j,a+b+l],k]=1
        out.append((np.array(T,dtype=np.int64).reshape(-1,3),M))
    return out

def rref(M,p):
    M=np.array(M,dtype=np.int64,copy=True)%p
    m,n=M.shape; h=0; piv=[]
    for j in range(n):
        nz=np.flatnonzero(M[h:,j]);
        if not len(nz): continue
        i=h+nz[0]
        if i!=h: M[[h,i]]=M[[i,h]]
        M[h]=M[h]*pow(int(M[h,j]),-1,p)%p
        v=M[:,j].copy();v[h]=0
        ix=np.flatnonzero(v)
        if len(ix):M[ix]=(M[ix]-v[ix,None]*M[h])%p
        piv.append(j);h+=1
        if h==m:break
    return M,piv

def rank(M,p):return len(rref(M,p)[1])
def null(M,p):
    n=M.shape[1]; R,P=rref(M,p);Q=[j for j in range(n) if j not in set(P)]
    N=np.zeros((n,len(Q)),dtype=np.int64)
    if Q:
        N[Q,np.arange(len(Q))]=1
        if P:N[P,:]=-R[:len(P),Q]%p
    assert np.all((M@N)%p==0)
    return N

def reduced(a,b,c,r,t,method='spread'):
    alpha,beta,gamma=weights(a,b,c,r,method)
    if method=='spread':
        ell=[((i+1)*r)//a-(i*r)//a for i in range(a)]
        G=set(gamma)
        E=[(i,j) for i in range(a) for j in range(ell[i],b) if (t-alpha[i]-j)%r in G]
        B=np.zeros((a+b,len(E)),dtype=np.int64)
        C=np.zeros_like(B)
        for l,(i,j) in enumerate(E):
            B[i,l]+=1;B[(i+1)%a,l]-=1;B[a+j,l]+=1;B[a+j-ell[i],l]-=1
            C[i,l]=1;C[a+j,l]+=1;C[a+j-ell[i],l]-=1
        return E,B,C
    E=[v for v in range(a*b-r) if (t-v)%r in set(gamma)]
    B=np.zeros((a+b,len(E)),dtype=np.int64)
    for l,v in enumerate(E):
        i,j=divmod(v,b);I,J=divmod(v+r,b)
        B[i,l]+=1;B[I,l]-=1;B[a+j,l]+=1;B[a+J,l]-=1
    return E,B,None

def first_variation(a,b,c,r,p,method='spread',seed=123,tries=2):
    # Independent all nonzero Fourier modes for each coordinate of each factor.
    B=blocks(a,b,c,r,method)
    KK=[null(M,p) for _,M in B]; LL=[null(M.T,p) for _,M in B]
    # Remove the two universal left relations by restricting to the row subspace
    # where the sums of each of the three groups vanish. We can keep all left basis
    # columns; the redundant rows are harmless for rank.
    kdim=sum(K.shape[1] for K in KK)
    ldim=sum(L.shape[1] for L in LL)
    if not kdim:return dict(initial_defect=0,derivative_rank=0,attempts=0)
    rng=np.random.default_rng(seed)
    kidx=np.cumsum([0]+[K.shape[1] for K in KK]);lidx=np.cumsum([0]+[L.shape[1] for L in LL]);best=0
    for attempt in range(tries):
        delta=rng.integers(0,p,size=(r,a+b+c),dtype=np.int64);delta[0]=0
        D=np.zeros((ldim,kdim),dtype=np.int64)
        for t,((T,M),K) in enumerate(zip(B,KK)):
            if not K.shape[1]:continue
            for u,L in enumerate(LL):
                if u==t:continue
                d=delta[(u-t)%r]
                coeff=(d[T[:,0]]+d[a+T[:,1]]+d[a+b+T[:,2]])%p
                block=(L.T@((M*coeff[None,:])@K%p))%p
                D[lidx[u]:lidx[u+1],kidx[t]:kidx[t+1]]=block
        best=max(best,rank(D,p))
        if best==kdim:break
    return dict(initial_defect=int(kdim),derivative_rank=int(best),attempts=attempt+1)


def balance_scan():
    n=0; maxmult=0; checks=0; prime_r=0; nondiv=0; maxspread=0
    # Full arithmetic scan of all ordered critical formats up to a=16,b=24;
    # actual block columns counted via circular convolution, not Jacobian ranks.
    for a in range(3,17):
      for b in range(a,25):
        for c in range(b,(a-1)*(b-1)+1):
          r=expected(a,b,c)
          assert b<=c<=r<=a*b and a<=r
          x,y,z=weights(a,b,c,r)
          P=np.bincount([(i+j)%r for i in x for j in y],minlength=r)
          count=np.zeros(r,dtype=np.int64)
          for k in z: count+=np.roll(P,k)
          assert min(P)>=1 and max(P)<=3
          assert count.min()>=a*b*c//r and count.max()<=ceildiv(a*b*c,r)
          assert count.sum()==a*b*c and count.max()<=a+b+c-2
          maxmult=max(maxmult,int(P.max()));maxspread=max(maxspread,int(count.max()-count.min()))
          n+=1;checks+=r;nondiv+=int(r%a!=0 and r%b!=0 and r%c!=0)
    print('BALANCE_SCAN',dict(formats=n,blocks=checks,all_three_nondivisible=nondiv,max_pair_multiplicity=maxmult,max_block_spread=maxspread),flush=True)


def rank_scan():
    # Small representative examples, not a new-format count.
    formats=[(3,3,3),(3,4,4),(3,5,5),(4,4,4),(4,4,5),(4,4,6),(4,5,6),(4,7,8),(5,5,5),(5,6,7),(5,8,9),(6,6,6),(6,7,10),(7,8,9),(7,9,12),(8,8,9),(9,10,12)]
    for a,b,c in formats:
      r=expected(a,b,c)
      for p in [1009,1013]:
        BB=blocks(a,b,c,r)
        total=0
        for t,(T,M) in enumerate(BB):
            E,B,C=reduced(a,b,c,r,t)
            assert len(E)==len(T)-c
            k=len(T)-rank(M,p)
            assert k==len(E)-rank(B,p)==len(E)-rank(C,p),(a,b,c,r,t,p)
            total+=k
        assert total>=0
      v=first_variation(a,b,c,r,1009,seed=13579)
      w=first_variation(a,b,c,r,1013,seed=97531)
      print('RANK',a,b,c,r,'p1009',v,'p1013',w,flush=True)

if __name__=='__main__':
    if '--balance' in sys.argv:balance_scan()
    else:rank_scan()
