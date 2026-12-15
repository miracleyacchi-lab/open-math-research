"""Exact integer and normalized Fourier replay of the many-strip theorem.
No literal tensor rank is inferred from this reduced regression alone.
"""
from math import gcd,isqrt
import numpy as np

def partition(a,b,k,eta,c):
    L=a+b-2;d=k*(b-1)-eta;E=L+d;r=a*b-E
    assert a<=b<c<(a-1)*(b-1) and r==(a*b*c+L+c-1)//(L+c)
    G=a-k-3;q=k+eta;alpha=G*k+q+k*(k+1);J=2*a
    et=(k+1)*c-r;p=(alpha-1)//(k+1)
    assert k<=et and (k+1)*et<alpha*(a-k-1)
    j=(et+p-1)//p
    assert j<=J and j*k<=et
    e=[k]*j+[0]*(J-j)
    left=et-j*k
    for i in range(j):
        add=min(p-k,left);e[i]+=add;left-=add
    assert left==0
    n=[((k+1)*b*z+alpha-1)//alpha+5*a+2 for z in e]
    hi=[]
    for i,z in enumerate(e):
        n[i]+=(-n[i]-z)%(k+1)
        hi.append(b-1-(b-1+z)%(k+1))
    rest=r-sum(n)
    assert rest>=0 and rest%(k+1)==0
    for i in range(J):
        take=min(rest,hi[i]-n[i])
        assert take>=0 and take%(k+1)==0
        n[i]+=take;rest-=take
    assert rest==0 and sum(n)==r and sum((ni+z)//(k+1) for ni,z in zip(n,e))==c
    for ni,z in zip(n,e):
        u=(ni+z)//(k+1)
        assert z<u<ni<b
        if z:
            assert (k+1)*b*z<=alpha*ni-((G-q)+(G+1)*(k+1))*z-(k+1)*q*k+(k+1)*G
    return J

def prime(n):
    p=((1009+n-1)//n)*n+1
    while True:
        if all(p%i for i in range(2,isqrt(p)+1)):
            return p
        p+=n

def rref(M,P):
    M=np.array(M,dtype=np.int64)%P
    t=0
    for j in range(M.shape[1]):
        ids=np.flatnonzero(M[t:,j])
        if not len(ids):
            continue
        i=t+ids[0]
        M[[i,t]]=M[[t,i]]
        M[t,j:]=M[t,j:]*pow(int(M[t,j]),-1,P)%P
        col=M[:,j].copy();col[t]=0
        M[:,j:]=(M[:,j:]-col[:,None]*M[t,j:])%P
        t+=1
        if t==M.shape[0]:
            break
    return M,t

def pack(a,k,eta,b,n,e):
    q=k+eta;G=a-k-3;u=(n+e)//(k+1)
    bins=[];row=[];shift=e+k
    for j in range(b):
        owned=j<n;width=e-k*owned
        if not width:
            continue
        if shift+width>n:
            bins.append(row);row=[];shift=k if len(bins)<q else u
        assert shift+width<=n
        row.append((j,shift-k*owned))
        shift+=width
    bins.append(row)
    assert len(bins)<=G
    return bins

def exact(a,k,eta,b,n,e):
    u=(n+e)//(k+1);q=k+eta
    P=prime(n)
    root=next(t for g in range(2,P) if (t:=pow(g,(P-1)//n,P))!=1
              and all(pow(t,i,P)!=1 for i in range(1,n) if n%i==0))
    roots=[pow(root,i,P) for i in range(n)]
    rng=np.random.default_rng(58217+a*191+k*13+e*29)
    degree=np.arange(e)
    for attempt in range(50):
        p1=rng.integers(0,P,size=n)
        spec=[]
        for z in roots:
            tests=[[-pow(z,l,P) for l in range(e)]]
            for h in range(1,k):
                tests.append([sum(int(p1[m-l])*pow(z,m,P) for m in range(h*u,(h+1)*u))%P
                              for l in range(e)])
            reduced,rank=rref(tests,P)
            if rank!=k or not np.array_equal(reduced[:,:k],np.eye(k,dtype=np.int64)):
                break
            spec.append(np.concatenate([-reduced[:,k:].T,np.eye(e-k,dtype=np.int64)],axis=1)%P)
        if len(spec)==n:
            break
    else:
        raise AssertionError("no generic p1 witness")
    pb=[1]
    for z in roots[k*u:]:
        nxt=[0]*(len(pb)+1)
        for i,x in enumerate(pb):
            nxt[i]=(nxt[i]-z*x)%P;nxt[i+1]=(nxt[i+1]+x)%P
        pb=nxt
    offs=np.cumsum([e]+[e-(k*(j<n)) for j in range(b-1)])
    N=e+b*e-n*k
    blocks=[]
    for i,row in enumerate(pack(a,k,eta,b,n,e)):
        first=0 if i<q else u
        A=np.zeros((n-first,N),dtype=np.int64)
        if first==0:
            for l in range(e):
                A[l:l+len(pb),l]=-np.array(pb,dtype=np.int64)
        for j,v in row:
            B=spec[j] if j<n else np.eye(e,dtype=np.int64)
            A[max(v,first)-first:v+e-first,offs[j]:offs[j]+len(B)] += B[:,max(0,first-v):].T
        blocks.append(A)
    rank=rref(np.concatenate(blocks),P)[1];assert rank==N
    return rank,gcd(n,u)

if __name__=="__main__":
    total=parts=0
    for a in range(5,46):
        B=100*a**4
        for k in sorted({1,(a-3)//2,max(1,(a-3)//4)}):
            for eta in sorted({0,a-2*k-3}):
                for b in (B,B+1,B+a,B+B//11):
                    d=k*(b-1)-eta;L=a+b-2;E=L+d;r=a*b-E
                    for c in range((r-1)*L//(E+1)+1,r*L//E+1):
                        if b<c<(a-1)*(b-1):
                            parts+=partition(a,b,k,eta,c);total+=1
    tests=sumrk=badgcd=several=0
    for k in range(1,7):
        for a in (3*k+7,4*k+9):
            for eta in sorted({0,a-2*k-3}):
                for e in (k,k+1,k+3):
                    u=12+e
                    n=(k+1)*u-e;b=n+1
                    try:
                        pack(a,k,eta,b,n,e)
                    except AssertionError:
                        continue
                    rank,g=exact(a,k,eta,b,n,e)
                    sumrk+=rank;tests+=1;badgcd+=(g>1);several+=(k+eta>1)
    print("strict_integer_replays",total,"block_allocations",parts)
    print("normalized_GF_blocks",tests,"rank_sum",sumrk,"gcd_gt_one",badgcd,
          "multiple_mixed",several)
