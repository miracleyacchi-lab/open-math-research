"""Exact rational cover for the upper long flank. No randomized rank tests."""
from fractions import Fraction as F
from math import ceil, floor, isqrt
from collections import Counter

def construction():
    # Endpoint bounds. l is a lower bound for L; b0 for b/L.
    n=0
    for a in range(25,48):
      for s in range(8,(a-1)//3+1):
        W=s*(s-1)
        l=F(max(5*a-2,2*W+3))
        K=F(1,15)+1/l
        b0=1-(a-2)/l
        C=max(1,a*b0/(s+1)-1)
        assert a*b0-(s+1)-(2*s/F(15)+(7*s+4)/l)-2*a*K>2
        assert s-(4*s*s-2*s+W+2)/l>1+K
        assert C>8*K+11/l and b0>=(6*s+6)/l
        for Y in range(1,15):
            kp=W+Y
            l=F(max(5*a-2,2*kp+1))
            v0=(Y+1)/l
            rho=Y if Y%2==0 else 2 if Y==1 else Y-1
            cost=Y/F(kp)+2*v0+(1/F(rho)-1/F(kp))*(Y+1)/3
            if Y%2==0: cost+=v0/2
            assert cost<1
            if Y==1: assert (1-Y/F(kp)-v0)/2>F(1,3)+v0
            if Y%2==1: assert (1-Y/F(kp)-v0)*l/2>4
        # Single-private-donor rectangle checks.
        bmin=max(4*a,s*(s+1)+3-a)
        d=12
        if a>=3*s+2:
            assert (s+1)**2+d*s*s+9<=(a-s)*(bmin-s)
        else:
            assert a==3*s+1 and 2*s*(a-2)+1>4*W
            # b>2s(a-2), so q=1 short fallback is unnecessary.
        assert F(a*bmin,2)-(d+2)*s-4>max(4*a-6,2*bmin+4)
        # Large Y.
        M=3
        n+=1
        Y0=W
        l=F(max(5*a-2,Y0+s*(s+1)+1))
        K=M/F(Y0)+1/l
        loss=s*(2*M/F(Y0)+1/F(W))+(6*s+M+3)/l
        b0=1-(a-2)/l
        C=max(1,a*b0/(s+1)-1)
        B0=b0-(4*s+M+5+(5-s*(s+1))/F(s-1))/l-1/F(s-1)
        assert Y0>=10*M
        assert a*b0-(s+1)-loss-2*a*K>M+1
        assert s-1-(3*W+2)/l>M+K
        assert C>8*K+2/F(W)+9/l and B0>0
        assert a>=2*s+M
    print("PASS: construction endpoint groups",n)

def box(a,A,x,z,s,lo=1,hi=999):
    """a..A axes, x..z aspects, s layer, lo<Q<=hi."""
    a,A,x,z,s=map(F,(a,A,x,z,s))
    L,Z=1+x-2/a,1+z-2/A
    Q=max(F(lo),3/(1+(1-2/A)/x),s)
    q=min(A/(3+2*(1-2/a)/z),F(hi),s+1-s*(s+1)/(A*Z))
    if Q>=q or 3*s+1>A: return "empty"
    W=s*(s-1)
    if s>=8 and (q-s)*((q-s)*A*Z+2*W)<=3*W: return "width"
    b=a*x
    gamma=1+1/x
    K=ceil(q*gamma)
    xi=min(q*gamma/a+1/(a*b),1/(2+1/gamma))
    U=xi/(1-2*xi)
    u=Q-1
    assert u>U and u>1
    k=ceil(q+1+max(U,1/u))
    if not (3<=k<a and b>2*k-2): return
    lam=(A+max(K-1,k)-3)/(a*L)
    if not 0<lam<1: return
    ystar=F(isqrt(floor((1+(u/U-1)/lam)*10**12)),10**6)
    pen=lam*max(0,q-1-ystar)**2/((1-lam)*u)
    if k*(1-(k-1)/(b-k+1))<q+1+1/u+pen: return
    dlo=max(F(3),Q*(1+(1-2/a)/z))+k/(A*z)
    dhi=q*(1+(1-2/A)/x)+k/b
    assert dlo<dhi
    for j in range(floor(dlo),ceil(dhi)):
        D=j+1
        if D>a: return
        def cap(i): return min(a-D,a-1-max(0,k-i)*(D-1))
        if cap(j)<0: return
        alpha=max(0,dlo-j)
        assert 0<=alpha<=1
        for req,m0,m1 in [((k-1)**2,min(k-1,j),min(k-1,j+1)),
                          ((k-1)*D*(A-k),a-k,a-k),
                          ((k-1)*(D*(A-k)+k-1),a,a)]:
            low=min(m0,cap(j))
            high=min(m1,cap(j+1))
            assert 0<=low<=high
            if (low+alpha*(high-low))*b-high<req: return
    return "projective"

def split(a,A,x,z,s,depth=0):
    result=box(a,A,x,z,s)
    if result:
        counts[result]+=1
        return
    if a==A and z-x<x/8 and all(box(a,A,x,z,s,s+F(j,16),s+F(j+1,16)) for j in range(16)):
        counts["Q_split"]+=1
        return
    assert depth<24,(a,A,x,z,s)
    if A>a and (A+1)*x>a*z:
        m=(a+A)//2
        split(a,m,x,z,s,depth+1)
        split(m+1,A,x,z,s,depth+1)
    else:
        y=(x+z)/2
        split(a,A,x,y,s,depth+1)
        split(a,A,y,z,s,depth+1)

if __name__=="__main__":
    construction()
    counts=Counter()
    # E>3b, b>=4a and c>L+b imply Q>2 and 3s+1<=a<=47
    assert 3*16+1>47
    for s in range(2,16):
        for x,z in [(4,8),(8,16),(16,32),(32,64),(64,128),(128,256),(256,400)]:
            split(25,47,F(x),F(z),s)
    print("PASS: 25..47, 4 <= b/a <= 400, s=2..15, c>L+b")
    print(sum(counts.values()),sorted(counts.items()))
