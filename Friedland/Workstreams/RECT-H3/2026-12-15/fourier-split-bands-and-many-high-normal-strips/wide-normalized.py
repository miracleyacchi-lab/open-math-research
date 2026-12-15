"""Exact arithmetic + normalized Fourier-block coefficient replay.
This is not an independent literal tensor-rank test; actual lift is proved separately.
"""
from math import gcd, isqrt
import numpy as np

def partition(a,b,c,eta):
    L=a+b-2;E=2*b+a-3-eta;r=(a-2)*b-a+3+eta
    assert r==(a*b*c+L+c-1)//(L+c) and a<=b<c<(a-1)*(b-1)
    G=a-4;q=eta+1;alpha=G+q+2
    et=2*c-r;J=a+1;cap=(alpha-1)//2
    assert 0<=2*et<alpha*(a-2)
    e=[]
    for i in range(J):
        e.append(min(cap,et));et-=e[-1]
    assert et==0
    n=[(2*b*z+alpha-1)//alpha+3*z+2 for z in e]
    upper=[]
    for i,z in enumerate(e):
        n[i]+=(n[i]+z)%2
        upper.append(b-1-(b-1+z)%2)
    rest=r-sum(n);assert rest>=0 and rest%2==0
    for i in range(J):
        take=min(rest,upper[i]-n[i]);assert take>=0 and take%2==0
        n[i]+=take;rest-=take
    assert rest==0 and sum(n)==r and sum((ni+z)//2 for ni,z in zip(n,e))==c
    for ni,z in zip(n,e):
        assert 0<=z<(ni+z)//2<ni<b
        if z:
            assert 2*b*z<=(G+q+2)*ni-(3*G-q+2)*z+2*G-2*q
    return J

def pack(a,b,n,e,q):
    assert e>0 and (n+e)%2==0
    G=a-4;u=(n+e)//2
    # Each row is a list (column, lowest exponent).
    bins=[];row=[];shift=e+1
    for j in range(b):
        owned=j<n
        width=e-owned
        if not width:
            continue
        if shift+width>n:
            bins.append(row);row=[];shift=1 if len(bins)<q else u
        assert shift+width<=n
        row.append((j,shift-owned))
        shift+=width
    bins.append(row)
    assert len(bins)<=G
    return bins

def prime(n):
    p=n+1
    while True:
        if all(p%i for i in range(2,isqrt(p)+1)):
            return p
        p+=n

def normalized_test(a,b,n,e,q):
    u=(n+e)//2
    P=prime(n)
    root=next(t for g in range(2,P)
           if (t:=pow(g,(P-1)//n,P))!=1
           and all(pow(t,k,P)!=1 for k in range(1,n) if n%k==0))
    roots=[pow(root,i,P) for i in range(n)]
    pb=[1]
    for z in roots[u:]:
        nxt=[0]*(len(pb)+1)
        for i,x in enumerate(pb):
            nxt[i]=(nxt[i]-z*x)%P
            nxt[i+1]=(nxt[i+1]+x)%P
        pb=nxt
    sizes=[e-(j<n) for j in range(b)]
    offs=np.cumsum([e]+sizes[:-1])
    N=e+sum(sizes)
    blocks=[]
    for row_i,row in enumerate(pack(a,b,n,e,q)):
        first=0 if row_i<q else u
        M=np.zeros((n-first,N),dtype=np.int64)
        if row_i<q:
            for k in range(e):
                M[k:k+len(pb),k]=-np.array(pb,dtype=np.int64)
        for j,v in row:
            base=offs[j]
            if j<n:
                for k in range(1,e):
                    if v+k>=first:
                        M[v+k-first,base+k-1]+=1
                    if v>=first:
                        M[v-first,base+k-1]-=pow(roots[j],k,P)
            else:
                for k in range(e):
                    if v+k>=first:
                        M[v+k-first,base+k]+=1
        blocks.append(M)
    M=np.concatenate(blocks)%P
    rank=0
    for j in range(N):
        ids=np.flatnonzero(M[rank:,j])
        assert len(ids)>0
        i=rank+ids[0]
        M[[i,rank]]=M[[rank,i]]
        M[rank,j:]=M[rank,j:]*pow(int(M[rank,j]),-1,P)%P
        M[rank+1:,j:]=(M[rank+1:,j:]-M[rank+1:,j,None]*M[rank,j:])%P
        rank+=1
    assert rank==N
    return N,P,gcd(n,u)

if __name__=="__main__":
    formats=parts=0
    for a in range(5,101):
        for eta in sorted({0,(a-5)//2,a-5}):
            B=100*a**3
            for b in (B,B+1,B+a-1,B+a,B+B//3):
                L=a+b-2;E=2*b+a-3-eta;r=(a-2)*b-a+3+eta
                for c in range((r-1)*L//(E+1)+1,r*L//E+1):
                    parts+=partition(a,b,c,eta);formats+=1
    ranks=cases=noncoprime=many=0
    for a in range(5,22):
        for q in sorted({1,(a-3)//2,a-4}):
            for e in range(1,(a+q-4)//2+1):
                n=4*a + (e%2)
                b=n+1
                try:
                    pack(a,b,n,e,q)
                except AssertionError:
                    continue
                N,P,g=normalized_test(a,b,n,e,q)
                assert N>0;cases+=1;ranks+=N;noncoprime+=(g>1);many+=(q>1)
    print("wide_strip_integer_replays",formats,"block_allocations",parts)
    print("exact_normalized_Fourier_blocks",cases,"compressed_rank_sum",ranks,
          "gcd_gt_one_blocks",noncoprime,"multiple_mixed_blocks",many)
