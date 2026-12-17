"""Rational interval replay: compressed Hessian planes and balanced blocks.
No tensor rank sampling. All inequalities use rational arithmetic.
"""
from fractions import Fraction as F
from math import ceil, floor, comb, isqrt
from collections import Counter

def construction():
    # Endpoint bounds. l is a lower bound for L; b0 for b/L.
    n=0
    for a in range(48,65):
      for s in range(6,(a+1)//2):
        W=s*(s-1)
        l=F(max(2*a-2,2*W+3))
        K=F(1,15)+1/l
        b0=1-(a-2)/l
        C=max(1,a*b0/(s+1)-1)
        assert a*b0-(s+1)-(2*s/F(15)+(7*s+4)/l)-2*a*K>2
        assert s-(4*s*s-2*s+W+2)/l>1+K
        assert C>8*K+11/l and b0>=(6*s+6)/l
        for Y in range(1,15):
            kp=W+Y
            l=F(max(2*a-2,2*kp+1))
            v0=(Y+1)/l
            rho=Y if Y%2==0 else 2 if Y==1 else Y-1
            cost=Y/F(kp)+2*v0+(1/F(rho)-1/F(kp))*(Y+1)/3
            if Y%2==0: cost+=v0/2
            assert cost<1
            if Y==1: assert (1-Y/F(kp)-v0)/2>F(1,3)+v0
            if Y%2==1: assert (1-Y/F(kp)-v0)*l/2>4
        # Single-private-donor rectangle checks.
        if s<20:
            bmin=max(a,s*(s+1)+3-a)
            d=19 if s<=7 else 12
            if a>=3*s+2:
                assert (s+1)**2+d*s*s+9<=(a-s)*(bmin-s)
            else:
                assert bmin-s>=max(d*s+3,s+1+6*s+3)
            assert F(a*bmin,2)-(d+2)*s-4>max(4*a-6,2*bmin+4)
        # Large Y. At s=15, M=13 follows only if the M=10 test fails.
        for M in ([10,13] if s==15 else [cap(s)]):
            n+=1
            Y0=8*W if s==15 and M==13 else W
            l=F(max(2*a-2,Y0+s*(s+1)+1))
            K=M/F(Y0)+1/l
            loss=s*(2*M/F(Y0)+1/F(W))+(6*s+M+3)/l
            b0=1-(a-2)/l
            C=max(1,a*b0/(s+1)-1)
            B0=b0-(4*s+M+5+(5-s*(s+1))/F(s-1))/l-1/F(s-1)
            assert Y0>=10*M
            assert a*b0-(s+1)-loss-2*a*K>M+1
            assert s-1-(3*W+2)/l>M+K
            assert C>8*K+2/F(W)+9/l and B0>0
            if s<=19:
                assert a>=2*s+M
            else:
                assert b0>(3*(4*s+(5-s*(s+1))/F(s-1))+M)/l+3/F(s-1)
                assert (a-s-M)*B0>loss
                assert F(1,2)>(5*s+M-1+(5-s*(s+1))/F(s-1))/l+1/F(s-1)
                assert all((m-1)*(s+1-m)>=2*s for m in range(4,M+1))
    print("PASS: construction endpoint groups",n)

def cap(s):
    return 3 if s<=9 else 7 if s<=14 else 13 if s==15 else 10 if s<=19 else s-9

def blocks(lo,hi,rows,base):
    """lo <= E/B <= hi; base <= B; rows <= number of available rows."""
    low,high=ceil(lo/2),ceil(hi/2)
    tau=lo/low
    if high>low: tau=min(tau,F(2*low,low+1))
    tau-=1/base
    k=floor(rows/high)
    return (k/max(min(2,hi/low+1/base),tau),tau) if k>=2 and tau>1 else (F(0),F(1))

def projected(C,Y,gamma,block,a):
    # n/m >= 1 - M/m; gamma <= L/B. Each successful upper test
    # bounds M/m independently; bisection need not be optimal.
    beta,tau=block
    lo,hi=F(0),min(F(1),C/((1-2/a)*gamma))
    T=min(Y,1/C)
    for _ in range(10):
        x=(lo+hi)/2
        u=x*gamma
        if (beta*u>=1 and beta*u*(1-1/tau)>C and
             beta*u*(1-1/tau+(u/tau-C)*T)>C*(1-C*T)): hi=x
        else: lo=x
    return 1-hi

def box(a,A,x,z,s,lo=1,hi=999):
    """a<=first axis<=A, x<=b/first<=z, s=floor(E/L)."""
    a,A,x,z,s=map(F,(a,A,x,z,s))
    L,Z=1+x-2/a,1+z-2/A
    Q=max(F(lo),3/(1+(1-2/A)/x),s)
    q=min(A/(2*(1+(1-2/a)/z)+(F(1,3) if x>=4 else F(0))),F(hi),s+1-s*(s+1)/(A*Z))
    if Q>=q: return "empty"
    W=s*(s-1)
    if 2*s+1>A: return "empty"
    if s>=6 and (q-s)*((q-s)*A*Z+2*W)<=cap(s)*W: return "wide"
    if x>=A and q<=a/4: return "folded"
    gamma,gammal=1+1/x,1+(1-1/a)/z
    QB=q*gamma
    K=ceil(QB)
    xi=min(QB/a+1/(a*a*x),1/(2+(F(1,3) if x>=4 else F(0))/(1+1/x)))
    if xi>=F(1,2): return
    eta=xi/(1-2*xi)
    C=min(1+eta,1+eta*(1/Q+(1-1/q)*(K-2)/(a*x-1)))
    p=(1-eta/Q)/(1+eta*(K-2)/(a*L))
    r=1-QB/a-1/(a*x)
    if r<=1/(a*x): return
    disc=(1+x)**2-4*x*r
    t=(1+x-F(isqrt(floor(disc*10**12))+1,10**6))/2
    assert 0<t<1 and t*(1+(1-t)/x)<r
    D=t
    B1=blocks(max(F(3),Q*gammal),QB,a,a*x-1)
    B2=blocks(Q*(1+x),q*(1+z+(z-1)/(a-1)),a*x,a-1)
    beta,tau=B1
    M,Y=Z,F(1)
    V=floor(Q)+1
    if V>=4:
        blo=max(F(0),a/(q+1/(a*L))-2-1/x)
        bhi=A/Q-2-(1-2/a)/z
        for t in range(2,V//2+1):
            g=V-t
            N1=A+g-1
            C0=(A-2)*(A-Q*(1+(1-2/a)/z))+N1
            if g-1>bhi and (t-1-bhi)*a*x>=C0:
                U=C0/(g-1-bhi)
                if U<a*x and (ceil(F(V,t))-2)*U<=blo*a*x:
                    M=min(M,1+(max(0,U+N1/(a-QB)-2))/a)
                    Y=min(Y,M/L)
    for turn in range(5):
        if M<x-(K-1)/a: C,p=1+eta/Q,1-eta*Y/Q
        G,h=p*Q-1,C*q
        if G<=0: break
        if beta*(p-gamma/tau)>p:
            lim=p/(beta*(p-gamma/tau))
            M=min(M,1+z*lim)
            Y=min(Y,1-(1-lim)/gamma)
        l1=projected(C,Y,gammal,B1,a)
        l2=projected(C,Y,1+x,B2,a)
        if l1>0: M=min(M,1/l1)
        if l2>0: M=min(M,z/l2)
        Y=min(Y,M/L)
        lam=min(F(1,2),l1,l2)
        T=lam*(1-lam) if l1+l2<1 else l1*l2-(l1+l2-1)**2/2
        v=(h-1+1/G)/a
        hmax=(D-1/a)*G-1/a
        if T>0 and (M/G+1/a<=D or
             (hmax>0 and hmax*lam/2>v and hmax*hmax/2>((h-1)*M+D)/a)):
            M=min(M,v/T)
            Y=min(Y,M/L)
        rho0=h/G
        r1=1-QB/a-(h+rho0+2)/(a*a*x)
        disc=(1+x)**2-4*x*r1
        tt=(1+x-F(isqrt(floor(disc*10**12))+1,10**6))/2

        if tt>0: assert tt<1 and tt*(1+(1-tt)/x)<r1
        D1=tt
        if tt>0 and M*rho0+1/a<D1 and M+(h+rho0+2)/a<x and h+rho0+2<a:
            return "submersion"
    if M>x-1 or h>=a: return
    n0=r*x
    q0=floor(max(F(3),Q*(1+(1-2/a)/z)))
    H=h*M/x
    for frac in [0,1]:
        u=2 if frac else 0
        k=frac*(x-1)/2
        if a-u<=h:continue
        nr=n0-k/a
        rho=(1-(h+u)/A)*M+k/a+1/(a*a)
        if nr<2*rho: continue
        right=gamma*(1+h*M/((a-u-h)*M+k))
        for n in range(2,13):
            pi=1-n*(n-1)/(2*a*x)
            if pi<=0: break
            def dim(n):
                return sum((-1)**i*comb(n,i)*comb(int(a)-1-i*q0+n,n)
                 for i in range(min(n,int((a-1)//q0))+1))
            B=dim(n);Bb=dim(n-1)
            T=(1-n*H*Bb/B)*min(B/(A*A),nr)-n/a
            cost=n*K*H/(a*a)
            for ep in (F(1,10),F(1,5),F(3,10),F(1,20),F(2,5)):
                if ep*T>cost and (right/(1-cost/(ep*T)))**n*rho<(1-ep)*pi*T:
                    return "mixedL" if frac else "mixed"

def split(a,A,x,z,s,depth=0):
    result=box(a,A,x,z,s)
    if s==1 and not result and box(a,A,x,z,s,1,F(8,5)) and box(a,A,x,z,s,F(8,5),2): result='low_split'
    if result:
        counts[result]+=1
        return
    if a==A and z-x<x/8 and all(box(a,A,x,z,s,s+F(j,16),s+F(j+1,16)) for j in range(16)):
        counts["Q_split"]+=1;return
    assert depth<21,(a,A,x,z,s)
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
    # 2s+1<=a<=64 after the canonical reductions.
    assert 2*32+1>64
    for s in range(1,32):
        for x,z in [(1,2),(2,4),(4,8),(8,16),(16,32),(32,64),(64,128),(128,256),(256,400)]:
            split(48,64,F(x),F(z),s)
    print("PASS: 48..64, 1 <= b/a <= 400, s=1..31")
    print(sum(counts.values()),sorted(counts.items()))
