"""Finite exact arithmetic controls only; no full tangent rank assertion."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cr
from math import comb

assert Q(101,100)*Q(11,5)*Q(3,4)+Q(10,7)<Q(396,100)
assert Q(101,100)*Q(3,4)+Q(11,5)*Q(10,7)<Q(396,100)
assert 4*Q(199,200)**2>Q(396,100)
shadow=[0]
for n in range(1,8):
    d=1 if n<=5 else 2
    seg=list(cr(range(5),d))[:n]
    shadow.append(len({tuple(sorted(m+(i,))) for m in seg for i in range(5)}))
assert shadow==[0,5,9,12,14,15,19,22]
for i in range(8):
    for j in range(8-i):
        assert shadow[i]+shadow[j]>=shadow[i+j]
print("lex shadows:",shadow)
count=0
for a in range(5,31):
    b=300*a
    L=b+a-2
    # Monotone lower bound on R using the worst E and up to max(a,7) omitted labels.
    R=a*b-2*L+3-max(7,a)
    assert (a-3)*(b+3)<=R
    assert 2*(a-2)*(R-1)>2*a*b+R
    if a in (5,6):
        assert R>=comb(a+6,7)
    for e in range(1,8):
        for f in range(e):
            for z in range(0,a if a>6 else 1):
                count+=1
                Mz=sum(max(0,min(i,a-2)-z) for i in range(a))
                M=a*(a-1)//2-1
                if a==5 and f>=5:
                    assert (a*e-shadow[e])*b+(a*e)**2//4<R*f
                else:
                    assert Mz*(b-f-z)+(R-a)*z>(a*b-R)*f+a*f*(e-f)+M*f
print("sequential and pencil parameter cases:",count)
n=0
for a in (5,6,7,12):
    for b in (300*a,301*a+5):
        L=a+b-2
        for d in range(1,L-2):
            E=L+d
            r=a*b-E
            assert (3*L-12)*(2*L+3)>(3*L-4)*(2*L-3)
            # Endpoint giving smallest allowed c for this r.
            c=((r-1)*L)//(E+1)+1
            if c*E>r*L:
                continue
            assert c>L
            if 10*d>=7*L and 4*d<=3*L:
                assert 25*c>46*L and 5*c<11*(c-L)
            # Check every arithmetically possible nonzero u at m=1.
            for u in (1,2):
                if u*(c-L+1)*L>=c*d:
                    continue
                H=u+1
                assert (H+4)*(d-u)>H*(E-H)
            if 100*d>=44*L:
                assert 7*(d-1)>3*(L-2)
            if 100*d>=68*L:
                assert 6*(d-2)>4*(L-2)
            n+=1
print("first-layer admissible endpoints:",n)
print("PASS: constants and finite integer controls only")
