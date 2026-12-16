"""Rational interval replay: compressed Hessian planes and balanced blocks.
No tensor rank sampling. All inequalities use rational arithmetic.
"""
from fractions import Fraction as F
from math import ceil, floor, comb, prod, isqrt
from collections import Counter

def blocks(lo,hi,rows,base):
    """lo <= E/B <= hi; base <= B; rows <= number of available rows."""
    low,high=ceil(lo/2),ceil(hi/2)
    tau=lo/low
    if high>low: tau=min(tau,F(2*low,low+1))
    tau-=1/base
    k=floor(rows/high)
    return (F(k,2),tau) if k>=2 and tau>1 else (F(0),F(1))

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
    q=min(F(hi),s+1-s*(s+1)/(A*Z))
    if Q>=q: return "empty"
    W=s*(s-1)
    if 2*s+1>A: return "empty"
    cap=s-(2 if s>=25 else 6 if s>=16 else 8)
    if s>=13 and (A*Z-s*(s+1))*(A*Z-s*(s+1)+2*W)<=cap*A*Z*W: return "wide"
    if s>=8 and A*Z<=2*s*(s+1)+1:
        q=min(q,s+F(1,2)-s*(s-1)/(A*Z))
        if Q>=q: return "short_bins"
    gamma,gammal=1+1/x,1+(1-1/a)/z
    QB=q*gamma
    K=ceil(QB)
    xi=QB/a+1/(a*a*x)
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
    if V>=10:
        blo=max(F(0),a/(q+1/(a*L))-2-1/x)
        bhi=A/Q-2-(1-2/a)/z
        g=V-5
        N1=A+g-1
        C0=(A-2)*(A-Q*(1+(1-2/a)/z))+N1
        if g-1>bhi and (4-bhi)*a*x>=C0:
            U=C0/(g-1-bhi)
            if U<a*x and (ceil(F(V,5))-2)*U<=blo*a*x:
                M=min(M,1+(U+N1/(a-QB)-2)/a)
                Y=min(Y,M/L)
    jobs=[]
    for turn in range(5):
        if M<x-(K-1)/a: C,p=1+eta/Q,1-eta*Y/Q
        G,h=p*Q-1,C*q
        if G<=0: return
        if beta*(p-gamma/tau)>p:
            cap=p/(beta*(p-gamma/tau))
            M=min(M,1+z*cap)
            Y=min(Y,1-(1-cap)/gamma)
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
        if M<=x-1 and h<a: jobs.append((M,h))
    if not jobs: return
    M,h=jobs[-1]
    n0=r*x
    q0=floor(max(F(3),Q*(1+(1-2/a)/z)))
    H=h*M/x
    rho=(1-h/A)*M+1/(a*a)
    if n0<2*rho: return
    right=gamma/(1-h/a)
    for n in range(2,13):
        pi=1-n*(n-1)/(2*a*x)
        if pi<=0: break
        g=min(n,floor(a/q0))
        t=min(floor(a/g),q0)
        B=prod(comb(t+j-1,j) for j in
               ((n+g-1-i)//g for i in range(g)))
        T=(1-n*H/t)*min(B/(A*A),n0)
        cost=n*(1+K*H/a)/a
        for ep in (F(1,10),F(1,5),F(3,10),F(1,20),F(2,5)):
            if ep*T>cost and (right/(1-cost/(ep*T)))**n*rho<(1-ep)*pi*T:
                return "mixed"

def split(a,A,x,z,s,depth=0):
    result=box(a,A,x,z,s)
    if s==1 and not result and box(a,A,x,z,s,1,F(8,5)) and box(a,A,x,z,s,F(8,5),2): result='low_split'
    if result:
        counts[result]+=1
        return
    assert depth<25,(a,A,x,z,s)
    if A>a and (A+1)*x>a*z:
        m=(a+A)//2
        split(a,m,x,z,s,depth+1)
        split(m+1,A,x,z,s,depth+1)
    else:
        y=(x+z)/2
        split(a,A,x,y,s,depth+1)
        split(a,A,y,z,s,depth+1)

if __name__=="__main__":
    counts=Counter()
    # 2s+1<=a<=99 after the canonical reductions.
    assert 2*50+1>99
    for s in range(1,50):
        for x,z in [(1,2),(2,4),(4,8),(8,16),(16,32),(32,64),(64,128),(128,256),(256,400)]:
            split(65,99,F(x),F(z),s)
    print("PASS: 65..99, 1 <= b/a <= 400, s=1..49")
    print(sum(counts.values()),sorted(counts.items()))
