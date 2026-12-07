#!/usr/bin/env python3
"""Integer-only verification of the uniform quota band; not a Jacobian test."""
from random import Random

def ceildiv(x,y): return (x+y-1)//y

def parameters(s,m):
    d=s-1
    K=ceildiv(s*d*d,m+d)
    r=s*(m-d)+K
    e0=K//s
    j=1 if (m-d+e0-1)%2==0 else 2
    h=d-e0+j
    if j>e0: return None
    W=m-h; k=r-s*W; e=d-h; Q=h*h-k; A=Q-e*W; H=h-1
    S=r*(m+d)-s*m*m
    L=min(h,k,(d-2*e)//2)
    q3=1 if W%4==2 else 2
    q2=(W-6*q3)//4
    return d,r,e0,j,h,W,k,e,Q,A,H,S,L,q2,q3

def check(s,m,explicit=False):
    p=parameters(s,m)
    assert p is not None,(s,m)
    d,r,e0,j,h,W,k,e,Q,A,H,S,L,q2,q3=p
    assert s>=100 and m>=2*s and 0<=e<=d//3 and 1<=h<=d
    assert s<=k<3*s and k<=h*h and Q>=6*H and A>0
    assert 0<=S<m+d and s*A==k*(m-1)-S
    assert W%2==0 and q2>=1 and q3>=1 and W==4*q2+6*q3
    assert L>=16 and 8*q2*L>=9*m and 7<=q3*L
    z0,n=k//s,k%s
    zmax=z0+bool(n)
    assert A-zmax*H>=42
    assert all(z*H+1<=min(Q,z*(2*h-z-1)) for z in {z0,zmax})
    if not explicit: return S==0
    z=[z0+1]*n+[z0]*(s-n)
    R0=[zz*H for zz in z]; R1=R0.copy()
    odd=[i for i in range(s) if (A-R0[i])%2]
    for p0,i in enumerate(odd):
        if p0==len(odd)-1 and len(odd)%2:
            R0[i]-=1;R1[i]-=1
        elif p0%2==0:
            R0[i]+=1;R1[i]-=1
        else:
            R0[i]-=1;R1[i]+=1
    assert len(odd)%2==S%2
    for R in (R0,R1):
        assert sum(R)==k*H-(S%2)
    xys=[]
    for R in (R0,R1):
        D=[(A-ri)//2 for ri in R]
        assert all((A-ri)%2==0 for ri in R)
        assert sum(D)==k*W//2-S//2
        D[0]+=S//2
        assert min(D)>=21 and 4*max(D)<9*m
        y=[di%2 for di in D]
        upper=[3*q3+((di-3*q3)%2) for di in D]
        need=q3*k-sum(y)
        assert need>=0 and need%2==0 and sum(upper)>=q3*k
        for i in range(s):
            add=min(need,upper[i]-y[i]); y[i]+=add; need-=add
        assert need==0
        x=[(di-3*yi)//2 for di,yi in zip(D,y)]
        assert sum(x)==q2*k and sum(y)==q3*k
        assert all(0<=xi<=q2*L and 0<=yi<=q3*L and 2*xi+3*yi==di for xi,yi,di in zip(x,y,D))
        rr=[max(0,A-4*xi-6*yi) for xi,yi in zip(x,y)]
        assert all(ri<=target for ri,target in zip(rr,R))
        xys.append(rr)
    for zz,Ri,Rj in zip(z,*xys):
        M=2*zz*H; J=min(Q,zz*(2*h-zz-1))
        assert max(0,Ri+Rj-M,Ri-J,Rj-J)==0
    return S==0

if __name__=='__main__':
    total=perfect=0
    for s in range(100,201):
        for m in range(2*s,(s-1)**2//2-(s-1)+1):
            perfect+=check(s,m);total+=1
    print('band exhaustive arithmetic',total,'perfect',perfect)
    rng=Random(20261207); total=perfect=0
    for _ in range(2000):
        s=rng.randrange(100,1001)
        m=rng.randrange(2*s,(s-1)**2//2-(s-1)+1)
        perfect+=check(s,m,True);total+=1
    print('explicit quota arrays',total,'perfect',perfect)
    total=0
    for s in range(100,151):
        d=s-1
        for m in range(d*d//2-d+1,d*d-d+1):
            if parameters(s,m) is not None:
                check(s,m);total+=1
    print('additional parity-compatible arithmetic',total)
    print('ALL_INTEGER_CHECKS_PASS')
