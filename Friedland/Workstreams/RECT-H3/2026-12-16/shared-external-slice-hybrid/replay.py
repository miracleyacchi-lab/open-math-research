# RECT-H3 shared-external-slice-hybrid regression, 2026-12-16.
# Reproduces the local finite-field checks with merged prior_plan helper.
# Requires numpy and numba. No finite-field test is a premise of PROOF.md.
# Local run: 240 shared slices, 1080 two-row residuals, three hybrid-local
# and three common-x,z global ranks all succeeded. Local full C++ scan
# 9<=a<=12,b<=18,c>=a+b,E>3b: 1019; 58 local additions among prior
# two-core failures; 4 global additions vs two-core, 3 vs all partitions.
# Wider scan timed out; not a complete count. Full C++ and logs in local ZIP.
import numpy as np
from numba import njit
P=1009
rng=np.random.default_rng(202612160449)
def cd(n,d):return (n+d-1)//d
def mincost(s,w,B,n,c,mixed=True):
    if w==0:return 0
    own=s*B-w;u=cd(w,s);Q=max(0,c-own);v=n-own
    ans=cd(w*max(0,Q-v//u),min(B,w))
    if mixed and w>B and u>1:
        H=min(Q,v//u);h0=max(0,(v-Q)//(u-1))
        for h in {0,H,min(H,h0),min(H,h0+1)}:
            k=min(Q-h,v-u*h)
            ans=min(ans,k+cd(w*(Q-h-k),B))
    return ans
@njit
def elim(A,full,inv):
    A=A.copy();m,n=A.shape;k=0;piv=[]
    for j in range(n):
        i=k
        while i<m and A[i,j]==0:i+=1
        if i==m:continue
        for l in range(j,n):A[k,l],A[i,l]=A[i,l],A[k,l]
        d=inv[A[k,j]]
        for l in range(j,n):A[k,l]=A[k,l]*d%1009
        for h in range(0 if full else k+1,m):
            if h==k:continue
            x=A[h,j]
            if x==0:continue
            for l in range(j,n):A[h,l]=(A[h,l]-x*A[k,l])%1009
        piv.append(j);k+=1
        if k==m:break
    return A,piv
inv=np.array([0]+[pow(i,-1,P) for i in range(1,P)],dtype=np.int64)
def null(A):
    R,p=elim(A,True,inv);n=A.shape[1];f=[i for i in range(n) if i not in p]
    N=np.zeros((n,len(f)),dtype=np.int64)
    for k,i in enumerate(f):
        N[i,k]=1
        for l,j in enumerate(p):N[j,k]=-R[l,i]%P
    return N
def rank(A):return len(elim(A,False,inv)[1])
def vec(n):return rng.integers(0,P,n,dtype=np.int64)
def local_rank(a,B,c,x,z,ids,ys):
    W=null(np.array([np.kron(x[i],ys[i])%P for i in ids],dtype=np.int64).reshape(len(ids),a*B))
    e=W.shape[1];W=W.reshape(a,B,e);rows=[]
    for i in range(len(x)):
        X=np.einsum('a,abe->be',x[i],W)%P
        if i in ys:
            Y=np.einsum('b,abe->ae',ys[i],W)%P
            X=np.vstack((X,Y))
        rows.append(np.kron(X,z[i].reshape(1,c))%P)
    return e,rank(np.concatenate(rows,axis=0))
def test_slice_cases():
    global rng
    rng=np.random.default_rng(202612160449);tests=0;retries=0
    for _ in range(240):
        B=int(rng.integers(1,9));groups=int(rng.integers(2,5))
        sizes=[int(rng.integers(1,6)) for _ in range(groups)];a=sum(sizes)
        es=[int(rng.integers(0,min(s*B,B+max(0,s-2))+1)) for s in sizes]
        ns=[s*B-e for s,e in zip(sizes,es)];n=sum(ns)
        act=[int(rng.integers(0,min(B+1,N)+1)) for N in ns];q=sum(act)
        m=int(rng.integers(0,a+2))
        expected=max(0,sum(max(0,e-s*q) for s,e,k in zip(sizes,es,act) if k==0)-m*max(0,B-q))
        for attempt in range(4):
            x=[];ys={};z=[];off=0
            for s,N,k in zip(sizes,ns,act):
                for j in range(N):
                    row=np.zeros(a,dtype=np.int64);row[off:off+s]=vec(s)
                    ys[len(x)]=vec(B);x.append(row);z.append(np.array([int(j<k)],dtype=np.int64))
                off+=s
            for j in range(m):x.append(vec(a));z.append(np.ones(1,dtype=np.int64))
            if not x:x=[vec(a)];z=[np.zeros(1,dtype=np.int64)]
            e,rr=local_rank(a,B,1,x,z,list(range(n)),ys)
            if e==sum(es) and e-rr==expected:break
        assert e==sum(es) and e-rr==expected
        retries+=attempt;tests+=1
    print('EXACT SHARED SLICE',tests,'cases; extra random attempts',retries,flush=True)
def two_row_regression():
    trials=0
    for B in range(2,6):
        for C in range(1,5):
            for e1 in range(1,B+1):
                for e2 in range(1,B+1):
                    for M in range(1,2*C+1):
                        n1=B-e1;n2=B-e2;n=n1+n2;d=min(C,M)
                        expected=(e1+e2)*d-max(0,e1+e2-B)*max(0,2*d-M)
                        for attempt in range(4):
                            x=[np.array([1,0],dtype=np.int64) for _ in range(n1)]+[np.array([0,1],dtype=np.int64) for _ in range(n2)]+[vec(2) for _ in range(M)]
                            ys={i:vec(B) for i in range(n)}
                            z=[np.zeros(C,dtype=np.int64) for _ in range(n)]+[vec(C) for _ in range(M)]
                            e,rr=local_rank(2,B,C,x,z,list(range(n)),ys)
                            if e==e1+e2 and rr==expected:break
                        assert e==e1+e2 and rr==expected
                        trials+=1
    print('TWO-ROW SHARED RESIDUAL',trials,'cases; B=3,e1=e2=2,C=2,M=3 rank=7, not 8',flush=True)
def hybrid_local(a,B,c,r,w,f,s):
    e=2*w+f*B;n=a*B-e;m=cd(e,B);sizes=[s,s]+[1]*f;es=[w,w]+[B]*f
    Ms=[mincost(si,ei,B,n,c-1) for si,ei in zip(sizes,es)]
    assert m+sum(Ms)<=r-n
    for attempt in range(4):
        x=[vec(a) for _ in range(r)];z=[vec(c) for _ in range(r)];ys={i:vec(B) for i in range(n)}
        for v in z:v[0]=0
        for i in range(n,n+m):z[i][:]=0;z[i][0]=1
        pos=off=0;ext=n+m
        for si,ei,Mi in zip(sizes,es,Ms):
            for i in range(pos,pos+si*B-ei):
                x[i]=np.zeros(a,dtype=np.int64);x[i][off:off+si]=vec(si)
            pos+=si*B-ei
            for i in range(ext,ext+Mi):
                x[i]=np.zeros(a,dtype=np.int64);x[i][off:off+si]=vec(si)
            ext+=Mi;off+=si
        assert pos==n and ext<=r
        ee,rr=local_rank(a,B,c,x,z,list(range(n)),ys)
        if ee==e and rr==e*c:break
    assert ee==e and rr==e*c
    print('HYBRID LOCAL',a,B,c,'rank',rr,'target',e*c,'m',m,'remaining costs',Ms,'attempt',attempt+1,flush=True)
def global_check(a,b,c,B,w,f,s,B0,e0):
    r=cd(a*b*c,a+b+c-2);E=a*b-r;e=2*w+f*B
    assert 2*B+B0==b and 2*e+e0==E
    hybrid_local(a,B,c,r,w,f,s)
    for attempt in range(4):
        x=[vec(a) for _ in range(r)];z=[vec(c) for _ in range(r)]
        st=0;vals=[]
        for BB,ee in [(B,e),(B,e),(B0,e0)]:
            n=a*BB-ee;ids=list(range(st,st+n));st+=n
            ys={i:vec(BB) for i in ids};vals.append(local_rank(a,BB,c,x,z,ids,ys))
        assert st==r
        if all(rr==ee*c for ee,rr in vals) and sum(ee for ee,rr in vals)==E:break
    assert all(rr==ee*c for ee,rr in vals) and sum(ee for ee,rr in vals)==E
    print('GLOBAL',a,b,c,'r',r,'E',E,'rank',sum(rr for ee,rr in vals),'target',E*c,'blocks',vals,'attempt',attempt+1,flush=True)
if __name__=='__main__':
    test_slice_cases()
    two_row_regression()
    global_check(10,14,25,6,8,2,4,2,9)
    global_check(11,17,48,7,10,1,5,3,11)
    global_check(12,18,41,7,10,2,5,4,19)
# Local run transcript (before merging helper into this file):
# EXACT SHARED SLICE 240 cases; extra random attempts 0
# TWO-ROW SHARED RESIDUAL 1080 cases; B=3,e1=e2=2,C=2,M=3 rank=7, not 8
# HYBRID LOCAL 10 6 25 rank 700 target 700 m 5 remaining costs [0, 0, 19, 19] attempt 1
# GLOBAL 10 14 25 r 75 E 65 rank 1625 target 1625 blocks [(28, 700), (28, 700), (9, 225)] attempt 1
# HYBRID LOCAL 11 7 48 rank 1296 target 1296 m 4 remaining costs [14, 14, 40] attempt 1
# GLOBAL 11 17 48 r 122 E 65 rank 3120 target 3120 blocks [(27, 1296), (27, 1296), (11, 528)] attempt 1
# HYBRID LOCAL 12 7 41 rank 1394 target 1394 m 5 remaining costs [4, 4, 33, 33] attempt 1
# GLOBAL 12 18 41 r 129 E 87 rank 3567 target 3567 blocks [(34, 1394), (34, 1394), (19, 779)] attempt 1
