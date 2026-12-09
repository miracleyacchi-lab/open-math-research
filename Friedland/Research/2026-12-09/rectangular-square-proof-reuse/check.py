"""Exact arithmetic and local rank controls; not a proof by finite extrapolation."""
import numpy as np
from itertools import product

def ceildiv(x,y): return -(-x//y)
def groups(S):
    assert S>=0 and S%2==0
    counts=[]
    for g in range(8,1,-1):
        q,S=divmod(S,g*(g-1));counts.append((g,q))
    assert S==0
    return counts

def cost(S):return sum(g*q for g,q in groups(S))

def check_profile(a,b,c):
    L=b+c-2; r=ceildiv(a*b*c,a+L);v=b*c-r;sigma=r*L-a*v
    dims=([3] if a%2 else [])+[2]*((a-3)//2 if a%2 else a//2)
    n=len(dims); prefix=[0]
    for d in dims:prefix.append(prefix[-1]+d)
    eps=v%2 if L%2==0 and a%2 else 0
    slack=[0]+[eps]*(n-1)+[sigma]
    N=[0]
    for m in prefix[1:-1]:
        if L%2==0:N.append((m*v+eps)//L)
        else:
            parity=(m*v)%2
            N.append(parity+2*((m*v-parity*L)//(2*L)))
    N.append(r)
    S=[m*v-j*L+x for m,j,x in zip(prefix,N,slack)]
    assert S[0]==S[-1]==0 and all(x>=0 and x%2==0 and x<2*L for x in S)
    assert 0<=eps<=sigma<a+L
    K=[N[i+1]-N[i] for i in range(n)]
    for i,(d,k) in enumerate(zip(dims,K)):
        B=cost(S[i+1]);P=max([g for g,q in groups(S[i]) if q]+[1]);G=max([g for g,q in groups(S[i+1]) if q]+[1]);r0=r-B;u=b-k;w=c-k;E=r0-k
        if d==2:
            assert 2<=k<=b, (a,b,c,i,'own',k)
            assert E>=(u+P)*(w+P)-P,(a,b,c,i,'scalar',E,u,w,P)
        else:
            assert i==0 and b<=k and 2*k<=3*b-2 and E>=0
            E0=r0-b+2
            assert E0>=3*(c-b)+10 and 2*E0>=b*(c-b+4)+2*(c-b)+2,(a,b,c,'conciseness',E0)
        if B:
            assert i+1<n and B<=K[i+1],(a,b,c,i,'next',B,K[i+1])
            j=2*G+d-3;assert r0>=j*(b+c-j),(a,b,c,i,'minrank',r0,j)
        local=d*(b*c-r0)-k*L+S[i]
        assert local<=d*B+S[i+1],(a,b,c,i,'carry',local,B,S[i+1])
    return n

def rank(A,p):
    A=np.array(A,dtype=np.int64)%p;k=0
    for j in range(A.shape[1]):
        ids=np.flatnonzero(A[k:,j])
        if not len(ids):continue
        i=k+int(ids[0]);A[[k,i]]=A[[i,k]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
        A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
        k+=1
        if k==A.shape[0]:break
    return k

def local_test(b,c,slopes,E):
    k=len(slopes);P=max(slopes.count(x) for x in slopes);u=b-k;w=c-k
    assert E>=(u+P)*(w+P)-P
    rng=np.random.default_rng(20261209+100000*b+1000*c+17*k+E)
    X=np.array([[1,s] for s in slopes],dtype=np.int64)
    Y=np.eye(b,dtype=np.int64)[:k];Z=np.eye(c,dtype=np.int64)[:k]
    R=rng.integers(0,1009,(E,b),dtype=np.int64);T=rng.integers(0,1009,(E,c),dtype=np.int64)
    row=lambda x,y,z:np.einsum('i,j,k->ijk',x,y,z).ravel()
    A=[];e2=np.eye(2,dtype=np.int64)
    for x,y,z in zip(X,Y,Z):
        A.extend(row(q,y,z) for q in e2)
        A.extend(row(x,q,z) for q in np.eye(b,dtype=np.int64))
        A.extend(row(x,y,q) for q in np.eye(c,dtype=np.int64))
    for y,z in zip(R,T):A.extend(row(q,y,z) for q in e2)
    A=np.stack(A);S=sum(slopes.count(x)*(slopes.count(x)-1) for x in set(slopes))
    pred=min(2*b*c,k*(b+c)+2*E-S)
    ranks=[rank(A,p) for p in (1009,1013)]
    print('local',b,c,slopes,E,'expected',pred,'actual',ranks,flush=True)
    assert max(ranks)==pred
    return ranks==[pred,pred]

if __name__=='__main__':
    assert all(7*cost(S)<=S+56 for S in range(0,56,2))
    profiles=blocks=0
    for a in [180,181,182,199,200,255,256,511,512,999,1000]:
        for b in [a,a+1,a+2,2*a,2*a+1,10*a,10**6+1]:
            for s in (range(1,a-17) if a<=200 and b<=2*a+1 else sorted({1,2,3,4,5,6,7,8,9,10,a//4,a//2,3*a//4,a-19,a-18})):
                if a%2 and b-a+2*s<10:continue
                blocks+=check_profile(a,b,b+s);profiles+=1
    print('profiles',profiles,'blocks',blocks,flush=True)
    cases=[(5,7,[0,0,1]),(6,8,[0,0,1,2]),(8,9,[0,0,0,1,2,3]),(9,12,[0,0,1,1,2,3,4]),(10,14,[0,0,0,1,1,2,3,4]),(12,16,[0,0,0,0,1,2,3,4,5]),(8,13,[0,1,2,3,4,5]),(12,18,[0,0,1,1,2,3,4,5,6,7])]
    both=0
    for b,c,sl in cases:
        k=len(sl);P=max(sl.count(x) for x in sl);E=(b-k+P)*(c-k+P)-P
        for E0 in (E,E+3): both+=local_test(b,c,sl,E0)
    print('local controls both primes',both,'/',2*len(cases),flush=True)
