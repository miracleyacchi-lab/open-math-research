# Independent exact determinant and second-moment computation in Q[Z]/(U).
from pathlib import Path
from fractions import Fraction
import random,json
from math import gcd
import sympy as s
ns={};exec(Path(__file__).with_name('audit.py').read_text().split('rng=random.Random(1052)')[0],ns)
z=ns['z'];rng=random.Random(9021052)
count=dict(trees=0,aligned_scales=0,determinant_checks=0,trace_checks=0,nonpositive_cases=0)
for beta in (2,5):
 for p,o,t in ns['candidates'](beta):
  n=o//2; vertices=list(ns['nodes'](t));count['trees']+=1
  for L in map(int,s.divisors(n)):
   q=n//L
   if not 2<=q<=10:continue
   x=beta**L;m=o//gcd(o,L);U,f,q0,B=ns['source'](beta,n,q,m);d=U.degree()
   if d>10:continue
   # Multiplication by Z in the quotient, column convention.
   A=s.zeros(d)
   for j in range(d-1):A[j+1,j]=1
   for j in range(d):A[j,d-1]=-U.nth(j)
   Abar=x*x*A.inv();I=s.eye(d)
   count['aligned_scales']+=1
   for _ in range(3):
    k=[rng.randint(0,q+1) for v in vertices];data=ns['build'](t,beta,iter(k));P=data[0]
    Q,S,b=ns['energy'](P,U,m,f,q0,beta,n,q)
    def ev(M):
     val=s.zeros(d)
     for c in Q.all_coeffs():val=val*M+c*I
     return val
    C=ev(A);Cbar=ev(Abar);R=C.det()
    assert R==s.resultant(U,P) and R!=0 and R%p==0
    count['determinant_checks']+=1
    second=(C*Cbar).trace()/d
    assert second==S.eval(x)/f and second**d>=R**2
    count['trace_checks']+=1
    if not ns['positive_and_D'](t,data,beta,L)[0]:count['nonpositive_cases']+=1
print(json.dumps(count,sort_keys=True,indent=2))
