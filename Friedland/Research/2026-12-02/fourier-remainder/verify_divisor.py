"""Exact modular checks for two-stage Fourier remainder theorem."""
import itertools, argparse
import numpy as np

def rr(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p; row=0; piv=[]
    for j in range(A.shape[1]):
        cand=np.flatnonzero(A[row:,j]);
        if not len(cand): continue
        i=row+int(cand[0]); A[[row,i]]=A[[i,row]];A[row]=A[row]*pow(int(A[row,j]),-1,p)%p
        ids=np.flatnonzero(A[:,j]);ids=ids[ids!=row];A[ids]=(A[ids]-A[ids,j,None]*A[row])%p
        piv.append(j);row+=1
        if row==A.shape[0]:break
    return A,piv

def rank(M,p):return len(rr(M,p)[1])
def kernel(M,p):
    R,P=rr(M,p);F=[i for i in range(R.shape[1]) if i not in P];K=np.zeros((R.shape[1],len(F)),np.int64)
    K[F,np.arange(len(F))]=1
    if P:K[P,:]=-R[:len(P),F]%p
    return K

def incidence(A,B,C,h,b,T):
    # Directly construct actual unperturbed Fourier incidence matrix at T.
    a,c=len(A),len(C);r=h*b;E=[]
    for i,x in enumerate(A):
        for jz,z in enumerate(C):
            rem=(T-x-z)%r
            if rem%h==0:E.append((i,a+rem//h,a+b+jz))
    E=np.array(E,dtype=np.int64);M=np.zeros((a+b+c,len(E)),np.int64)
    M[E.ravel(),np.repeat(np.arange(len(E)),3)]=1
    return M,E

def lam(A,B,C,h,T):
    a,b,c=map(len,(A,B,C));Q=np.zeros((h,a+b+c),np.int64)
    for i,x in enumerate(A):Q[x%h,i]=1
    for i,z in enumerate(C):Q[(T-z)%h,a+b+i]=-1
    return Q

def etas(b,L,p):
    result=[]
    for l in range(1,L+1):
        u=np.array([pow(j,l,p) for j in range(b)],np.int64);v=(b*u-u.sum())%p;eta=np.cumsum(v)%p
        assert np.array_equal((eta-np.roll(eta,1))%p,v);result.append(eta)
    return result

import math

def params(k,h,b,variant=0):
    q=k-1;L,d=divmod(h-1,q);d+=1;a=h+k
    assert k>=3 and h%k==0 and 2<=d<q and k%d==0 and b>=L+1+k+1
    S=set(range(L+1));ds=[1]*k;ds[k-d]=2
    for i in range(b-len(S)-sum(ds)):ds[(i+variant)%k]+=1
    P=[set() for i in range(k)];pos=L+1
    for i in reversed(range(k)):P[i]=set(range(pos,pos+ds[i]));pos+=ds[i]
    assert pos==b
    v=min(P[k-d]);Cg=[S|P[g%k]|({v} if g%k>=k-d else set()) for g in range(h)]
    A=list(range(h))+list(range(h,h+k));B=[h*j for j in range(b)]
    C=[h*v+g for g in range(h) for v in sorted(Cg[g])];c=len(C);r=h*b
    assert c==h//k*(a+b-2) and a*b*c==r*(a+b+c-2) and c<=r
    return q,L,A,B,C,Cg

def projections(h,k,p):
    q=k-1;L,d=divmod(h-1,q);d+=1
    I=np.eye(h,dtype=np.int64);D=I-np.roll(I,1,axis=0)
    V=[D[:,:q]-np.roll(D[:,:q],i*q,axis=0) for i in range(1,L+1)]
    P0=np.zeros((d,h),np.int64);P0[(np.arange(h)%q)%d,np.arange(h)]=1
    # The unique sum-zero coefficient vector alpha with D alpha=W is
    # prefix(W) minus its mean, when W has sum zero.
    P=P0@(I-pow(h,-1,p)*np.ones((h,h),np.int64))@np.tril(np.ones((h,h),np.int64))%p
    VV=np.concatenate(V,axis=1)
    assert rank(VV,p)==h-d and not np.any(P@VV%p)
    # Exact quotient identity for W supported on active 0..k-1 with sum zero.
    W=I[:,:q]-I[:,q:q+1]
    E=np.zeros((d,k),np.int64);E[(np.arange(k)-1)%d,np.arange(k)]=1
    assert not np.any((P@(W-np.roll(W,-1,axis=0))+E@W[:k])%p)
    return V,P

def flow_test(k,h,b,variant,p):
    q,L,A,B,C,Cg=params(k,h,b,variant);V,P=projections(h,k,p);count=0
    for w in range(h):
        d=(h-1)%q+1
        marked=np.array([((w-u)%h)%k>=k-d for u in range(k)])
        assert marked.sum()==d
        for j0 in sorted(set([0,1,b-1])):
            es=[(u,(j0-v-int(u>w))%b) for u in range(k) for v in Cg[(w-u)%h]]
            e=len(es);M=np.zeros((k+b,e),np.int64);N=np.zeros((k*(L+1)+b,e),np.int64);W=np.zeros((h,e),np.int64)
            for i,(u,j) in enumerate(es):
                M[u,i]=M[k+j,i]=1;N[k*(L+1)+j,i]=1
                for degree in range(L+1):N[u*(L+1)+degree,i]=pow(j,degree,p)
                W[u,i]=pow(j,L+1,p)
            assert rank(M,p)==e-(h-1),(k,h,b,w,j0)
            K=kernel(N,p);assert K.shape[1]==d-1,(k,h,b,w,j0,K.shape)
            WK=W@K%p
            assert rank(WK,p)==d-1
            assert not np.any(WK[:k][~marked]%p)
            assert rank(P@(WK-np.roll(WK,-1,axis=0)),p)==d-1
            count+=1
    return count

def blocks(k,h,b,variant,p,all_weights=False):
    q,L,A,B,C,Cg=params(k,h,b,variant);a,c=len(A),len(C);r=h*b;V,P=projections(h,k,p);et=etas(b,L+1,p)
    count=0
    for T in (range(r) if all_weights else sorted(set([0,1,k-2,k-1,k,h-1,h,r-1]))):
        M,E=incidence(A,B,C,h,b,T);K=kernel(M,p)
        assert M.shape[1]==a+b+c-2 and K.shape[1]==h-1
        D=[]
        for d in range(1,L+2):
            s=d*q if d<=L else -1;U=(T+s)%r;Q=lam(A,B,C,h,U)
            Mt,_=incidence(A,B,C,h,b,U);assert not np.any(Q@Mt%p)
            F=np.zeros_like(M);values=et[d-1][E[:,1]-a]
            for j,(i,_,z) in enumerate(E):F[i,j]=F[z,j]=values[j]
            D.append(Q@F@K%p)
            if d<=L:
                assert not np.any(P@D[-1]%p)
                assert rank(np.concatenate((V[d-1],D[-1]),axis=1),p)==q
        R=kernel(np.concatenate(D[:-1],axis=0),p);assert R.shape[1]==(h-1)%q
        assert rank(P@D[-1]@R%p,p)==(h-1)%q
        count+=1
    return count

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--all',action='store_true');ap.add_argument('--large',action='store_true');args=ap.parse_args()
    fc=fmt=0
    for k,d in [(4,2),(6,2),(6,3),(8,2),(8,4),(9,3),(10,5)]:
        h0=k*d
        for h in ((h0,h0+k*(k-1)) if args.large else (h0,)):
            for b in (h+k,h+k+3):
                for p in (1009,1013):
                    n=flow_test(k,h,b,1,p);fc+=n;fmt+=1
                    print('FLOW',k,h,b,p,n,'passed',flush=True)
    print('FLOW_TOTAL',fmt,'format/prime pairs',fc,'weights',flush=True)
    nc=fmt=0
    for k,h,b in [(4,8,12),(4,8,15),(6,12,18),(6,18,24),(8,16,24),(9,27,36)]:
        for p in (1009,1013):
            n=blocks(k,h,b,1,p,all_weights=(args.all and k==4 and h==8 and b==12));nc+=n;fmt+=1
            print('ACTUAL_BLOCKS',k,h,b,p,n,'passed',flush=True)
    print('ACTUAL_TOTAL',fmt,'format/prime pairs',nc,'weights',flush=True)
