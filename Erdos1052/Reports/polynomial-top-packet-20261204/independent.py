import json, math
from fractions import Fraction as F
from itertools import product
# Explicit quadratic interpolation identity, independent of symbolic resultants.
count=0
for c0,c1,c2 in product(range(-3,4),repeat=3):
    for x,y,z in [(1,2,4),(2,8,16),(4,16,32),(3,3,9),(-2,1,7)]:
        f=lambda t:c0+c1*t+c2*t*t-1
        assert (y-z)*f(x)+(z-x)*f(y)+(x-y)*f(z)==c2*(x-y)*(x-z)*(y-z)
        count+=1
# Actual source examples with a squarefree ordinary part; direct order checks via pow.
from sympy import factorint, cyclotomic_poly, Symbol
x=Symbol('x'); roots=0; sources=0
for a in range(1,41):
    v=2**a+1; ff=factorint(v)
    if ff.get(5,0)>2 or any(t!=1 for p,t in ff.items() if p!=5):continue
    Q=int(cyclotomic_poly(2*a,x).subs(x,2))
    for p in factorint(Q):
        if p==5:continue
        p=int(p); assert pow(2,a,p)==p-1 and (p-1)%(2*a)==0
        for r in factorint(2*a):assert pow(2,2*a//int(r),p)!=1
        roots+=1
    sources+=1
# Explicit checks for the eventual threshold via squared comparisons, no float or enormous powers.
thresholds=0
for D,L,T,m,q,B0 in product((1,2,5),(1,3),(1,2),(1,3),(1,2,5),(0,1,9)):
    A=12*D*L; V=D*(D+1)//2
    j=max(16,2*q*(B0+L+V+1),1024*(q*V*m*T*D*A*A)**2)
    J=(j-q*(B0+L))//(q*V)
    assert J>0 and 2*q*V*J>=j
    assert j*j>=64*(m*T*D*A)**2*(2*j+1)
    assert (16*q*V*m*T*D*A*A)**2*(2*j+1)<=j*j
    assert j*j>=196*(2*j+1)
    thresholds+=1
print(json.dumps(dict(quadratic_identities=count,ordinary_roots=roots,source_controls=sources,thresholds=thresholds)))
