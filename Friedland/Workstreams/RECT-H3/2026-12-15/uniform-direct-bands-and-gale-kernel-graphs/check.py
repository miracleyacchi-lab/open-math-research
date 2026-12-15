from fractions import Fraction as F
from math import ceil
from random import Random

rows=[
 (28,2,F('1.083'),F('.124'),F('.709'),F('.302')),
 (19,3,F('1.122'),F('.164'),F('.664'),F('.348')),
]
rng=Random(85757)
total=0
for C,q,h,g,xi,u0 in rows:
 A=C*q
 ell0=2-F(2,A)
 hmargin=(h-1)*(1-F(2,C))-F(2,C)
 slack=(1+F(2,C))/(q*(2*A-2))
 assert hmargin>slack
 arms=g-(2+2*g)/A
 assert arms>=h-1
 old=F(C,C+2)-F(1,A)
 rank=1-(1-xi)**2
 assert old>rank
 assert xi**2>F(2,A)
 psi=lambda u:xi*(1-F(1,q))-h*u+(u/ell0)*((h-F(1,4*q))*u-xi*(h-F(1,q)))
 assert (h-F(1,4*q))*u0<xi*(h-F(1,q))
 assert 2*(h-F(1,4*q))*u0/ell0 < h
 assert psi(u0) > (F('.008') if C==28 else F('.023'))
 case_m1=h/C+xi+F(3,A)
 case_m2=h/C+xi/2+F(3,2*A)+u0
 assert max(case_m1,case_m2)<1
 if C==28:
    y_1=F('1.084')/F('.36')/C
    y_2=2*F('1.084')/(C*F('.33'))
    n1=(1-g-F(1,A))/2
    n2=(1-g)/2
    assert n1>F('.429') and n2>=F('.438')
    assert y_1<n2*u0
    assert y_2<n2*F(11,12)
    assert F('.36')+y_1/u0+F(2,A)/u0 < F(6,7)
    assert F('.33')+y_2+F(2,A) < F(6,7)*xi
    assert F('.36')*(xi+F(1,A)) < F('.33')
 else:
    y=F('2.754')/C
    assert (1-g-F(1,A))/2>F('.409')
    assert y < ((1-g)/2)*u0
    assert F('.408')*F('2.754')>h
    assert F('.408')+y/u0+F(2,A)/u0 < 1
    assert F('.816')+y+F(2,A) < F(30,19)*xi
 n=0
 for trial in range(8000):
    a=rng.randint(A,3000)
    b=rng.randint(a, a*a//A)
    L=a+b-2; N=a*b
    clo=max(b+1,ceil(F(C*b*b,a)))
    chi=min((a-1)*(b-1)-1,N//q-L)
    if clo>chi:continue
    c=rng.randint(clo,chi)
    r=ceil(F(N*c,L+c)); E=N-r
    if E<q*L:continue
    Q=F(E,L); S=r*L-c*E
    assert 0<=S<L+c
    assert F(a, C)>=Q*F(b,a)
    assert (1+(h-1)*F(a,b))*(1-F(L,c)) > 1+F(S,c*E)
    assert F(r-a,N)>rank
    for m in (1,max(1,ceil(u0*a)-1),max(1,ceil(u0*a))):
       e=ceil(xi*a); Hb=h*Q*m
       if m<u0*a:
         assert ceil((Hb+e)/m)+m<a
       else:
         if C==28:
           x=min(ceil(F('.36')*m*a/b),ceil(F('.33')*a))
           y=ceil(F('1.084')*Q*m/x)
         else:
           x=ceil(F('.408')*m*a/b)
           y=ceil(F('2.754')*Q*b/a)
         assert x*y>Hb and x+y<=m
         assert (1-F(2*L,c))*min(e,m)*(Q-1)>x+y
    n+=1
 total+=n
 print(dict(C=C,Qmin=q,samples=n,exact_Psi=str(psi(u0))))
print(dict(total_shape_arithmetic_controls=total,actual_tangent_rank_tests=0))
