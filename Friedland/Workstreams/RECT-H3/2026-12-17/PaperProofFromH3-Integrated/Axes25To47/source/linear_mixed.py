"""Rational verification of uniform ratio intervals (not tensor ranks)."""
from fractions import Fraction as F
from math import ceil, floor, comb, prod
from collections import Counter
assert __debug__

def asymmetric(a,b,l,h,lo,hi):
    # b is always the lower endpoint b0 of a half-line.
    s=a-ceil(h); t=a-1-s; N1=a+s-1
    assert t==floor(l)>=2 and s-1>hi
    C0=(a-2)*(a-l)+N1; C=C0/b
    # Eliminate y > beta.  When 1-F already suffices no rank test is needed.
    X=C/lo
    assert X<F(1,2)
    if l-t<X:
        gap=(s-1)*(1-X)-hi
        assert gap>0 and X+F(a*a,b)<F(1,2)
        delta=C/gap+X/(t-1)
        chi=1-2*(s+1)*delta
        kmax=C0/(1-delta)**2
        f=C/(a-h)
        assert 0<delta<1 and chi>f and floor(f*kmax)+1<=s
        assert (1-(1+f)*X)*(chi-f)-f/b>C
    den=min(s-1-hi,F((s-1)*(t-1),t))
    cap=ceil(C0/den)-1
    return a-2+cap+floor(N1/(a-h))

def grouped(a,b,l,h,lo,hi):
    V=floor(max(F(a,4),l*b/(a+b-2)))+1
    assert V>=10
    g=V-5; N1=a+g-1
    C0=(a-2)*(a-l)+N1
    assert g-1>hi and (4-hi)*b>=C0
    u0=ceil(C0/(g-1-hi))
    assert 1<=u0<=b and (ceil(F(V,5))-2)*u0<=lo*b
    return a-3+u0+floor(N1/(a-h))

def ordered(a,b,q,h,Z,W):
    H=Z*W
    rho=floor(F(b,2)-H)
    N=(a-h)*b-F(b,2)
    assert rho>0 and N>=max(b,2*rho)
    rhs=F(a+b-2,b)*(1+H/rho)+H/b
    co=[1]+[0]*(a-1)
    for n in range(1,33):
        run=0; new=[]
        for j in range(a):
            run+=co[j]-(co[j-q] if j>=q else 0)
            new.append(run)
        co=new; B=sum(co)
        pi=1-F(n*(n-1),2*b)
        assert pi>0
        for eps in (F(1,5),F(2,5),F(1,10)):
            T=min(B,(1-eps)*N)
            bracket=1-F(n*a,N-T)
            if bracket>0 and (rhs/bracket)**n*rho<pi*T:
                return n
    raise AssertionError((a,b,q,h,H,rho,N))

def moving(a,b,q,h,Z,W):
    H=Z*W
    rho=ceil((a-Z)*W)
    N=(a-h)*b-a
    assert 0<Z<a and N>=2*rho and W<=b-a
    rhs=F(a+b-2,b)*a/(a-Z)
    ts=[min(q,(a+3-i)//4) for i in range(4)]
    assert min(ts)>=1 and sum(ts)<=a
    for n in range(4,9):
        ns=[(n+3-i)//4 for i in range(4)]
        assert min(ns)>=1 and sum(ns)==n
        B=prod(comb(t+u-1,u) for t,u in zip(ts,ns))
        pi=1-F(n*(n-1),2*b)
        zeta=1-H/b*sum(F(u,t) for t,u in zip(ts,ns))
        if zeta<=0: continue
        T=zeta*min(B,N)
        A=n*(a+ceil(h)*H/b)
        bracket=1-10*A/T
        if bracket>0 and (rhs/bracket)**n*rho<pi*T*F(9,10):
            return n
    raise AssertionError((a,b,q,h,H,rho,N))

def replay():
    totals=Counter()
    for a in range(7,240):
        b=(1000 if a<25 else 400 if a<100 else 100)*a
        ratio=F(a+b-2,b)
        low=a<40
        t=2 if low else 1
        for i in range(4 if low else a//4,ceil(F(t*a,2))):
            l=F(i,t); h=F(i+1,t)
            if l>=a*ratio/(2*ratio+F(1,3)): continue
            lo=max(F(1,3),a/(h+F(1,b))-2)
            hi=a*ratio/l-2
            if not low: hi=min(F(2),hi)
            if lo>hi: continue
            W=(asymmetric if low else grouped)(a,b,l,h,lo,hi)
            assert 1<=W<=b+1-ceil(h*b/(b-1))
            Z=h+3*ratio
            n=(ordered if low else moving)(a,b,floor(l),h,Z,W)
            totals[('A' if low else 'M',n)]+=1
    for key,v in sorted(totals.items()):print(*key,v)
    print('PASS',sum(totals.values()),'ratio intervals; all widths above the indicated bounds')
if __name__=='__main__': replay()
