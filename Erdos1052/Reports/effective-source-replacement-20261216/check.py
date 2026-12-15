"""Arithmetic regressions, not a verification of general proof or actual UPN instances."""
from fractions import Fraction
from itertools import product
from math import prod
import random
R=random.Random(1052)

def approx(E,us,ds,B):
    Ls=[4*max(1,len(us))*d for d in ds]
    T=prod(Ls)
    old={}
    for j in range(min(T,E)+1):
        key=tuple(((j*u)%E)*L//E for u,L in zip(us,Ls))
        if key in old:
            k=old[key]; t=j-k
            qs=[j*u//E-k*u//E for u in us]
            assert 1<=t<=T and all(q>=0 for q in qs)
            assert all(abs(t*u-E*q)*L<E for u,q,L in zip(us,qs,Ls))
            assert sum(d*q for d,q in zip(ds,qs))<=B*t
            g,s=divmod(E,t)
            rs=[u-g*q for u,q in zip(us,qs)]
            assert 4*sum(d*abs(r) for d,r in zip(ds,rs))<=g+1+4*B*t
            return t,qs,g,s,rs,T
        old[key]=j
    raise AssertionError("no box collision")

def ev(poly,z):
    return sum(c*prod(x**i for x,i in zip(z,p)) for p,c in poly.items())

def norm(poly):
    return sum(abs(c) for c in poly.values())

def fracmod(x,m):
    x=Fraction(x)
    return x.numerator*pow(x.denominator,-1,m)%m

n_approx=n_mod=n_neg=n_Q=n_odd=n_template=0
for b,G,l in [(2,3,3),(5,626,2)]:
    for idx in range(700):
        E=R.randrange(1,800) if b==2 else R.randrange(0,100)
        E=2*E+1 if b==2 else 8*E+4
        B=1+idx%2
        m=R.randrange(0,5)
        ds=[R.randrange(1,5) for _ in range(m)]
        rem=B*E
        us=[]
        for d in ds:
            u=R.randrange(rem//d+1); us.append(u); rem-=u*d
        t,qs,g,s,rs,T=approx(E,us,ds,B)
        n_approx+=1
        if g<3:continue
        zs=[Fraction(l**q)*Fraction(b)**r for q,r in zip(qs,rs)]
        M=b**g-l
        assert all(fracmod(z,M)==pow(b,u,M) for z,u in zip(zs,us))
        zero=(0,)*m
        P={}; Q={zero:1}
        # arbitrary synthetic polynomial; RHS denominator polynomial is 1 mod l
        for _ in range(8):
            p=tuple(R.randrange(d+1) for d in ds)
            P[p]=R.randrange(-12,13)
            if B==2 and p!=zero: Q[p]=l*R.randrange(-2,3)
        actual=[b**u for u in us]
        source=(b**E+1)//G
        assert G*source==b**E+1
        P[zero]=P.get(zero,0)+source*ev(Q,actual)-ev(P,actual)
        D=sum(d*max(-r,0) for d,r in zip(ds,rs))
        J=Fraction(b**D)*(G*ev(P,zs)-(l**t*b**s+1)*ev(Q,zs))
        assert J.denominator==1
        J=int(J)
        assert J%M==0 and J%l==(-pow(b,D,l))%l!=0
        C=max(1,norm(P),norm(Q))
        # exact bound without fractional exponent: raise to fourth power
        assert J**4 <= (C*(G+2)*l**(B*t))**4*b**(g+1+4*(B+1)*t)
        n_mod+=1
        n_neg+=any(r<0 for r in rs)
        n_Q+=len(Q)>1
print("weighted simultaneous approximation:",n_approx)
print("protected modular integer identities:",n_mod,"signed negative remainders:",n_neg,"nonconstant denominator controls:",n_Q)

# Exact affine block and numerator norm factor; actual word parity for binary odd-period.
for b,c,l in [(2,5,3),(5,2,2)]:
    for _ in range(1000):
        p=R.randrange(3,60)
        j=R.randrange(1,6); r=R.randrange(1,6)
        own=[]; cross=[]
        for i in range(j):
            h=R.randrange(1,5); w=R.randrange(0,5)
            if b==2 and (h+w)%2==0: w+=1
            own.append(h if b==2 else w)
            cross.append(w if b==2 else h)
        mult=[b**u*c**v for u,v in zip(own,cross)]
        M=prod(mult); V=0
        for mm in mult: V=mm*V+1
        U=M**r
        J=p
        for _ in range(r):
            for mm in mult:J=mm*J-1
        assert (M-1)*J==U*(M-1)*p-V*(U-1)
        A=sum(cross)
        # coefficient norms (upper bound, with distinct variables for each word and U)
        L_M=c**A; L_U=c**(r*A)
        L_V=sum(prod(c**v for v in cross[k:]) for k in range(1,j+1))
        assert L_U*(L_M+1)+L_V*(L_U+1)<=2*(j+1)*c**(2*r*A)
        qs=[R.randrange(0,3) for _ in range(j)]
        # signed exponents when q>0; when q==0 the exponent must be actual
        rs=[u if q==0 else R.randrange(-3,4) for u,q in zip(own,qs)]
        sub=[Fraction(c**v*l**q)*Fraction(b)**rr for v,q,rr in zip(cross,qs,rs)]
        den=prod(sub)-1
        if b==5 or j%2 or any(qs):
            assert fracmod(den,l)!=0
            n_odd+=1
        elif b==2:
            assert fracmod(den,l)==0
        n_template+=1
print("template affine and norm controls:",n_template,"protected denominator cases:",n_odd)
print("PASS (finite arithmetic regressions only)")
