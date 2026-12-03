from fractions import Fraction as F
from math import prod
from pathlib import Path
import json
J=json.loads(Path(__file__).with_name('prior_result.json').read_text())
B=prod(F(p+1,p) for p in J['prefix'])
f=len(J['frontier'])
# A proof of existence of a finite cutoff even without the special packing.
e0=41
while B*(1+F(1,5**e0))>=2:e0+=1
A=1
while B*(1+F(1,5**e0))*(1+F(1,2**A))>=2:A+=1
C=B*(1+F(1,5**e0))*(1+F(1,2**A))
k=2
while F(2*f+6*k+10,2**k)>=1-C/2:k+=1
T=F(2*f+6*k+10,2**k);U=C/(1-T)
assert U<2
print(json.dumps(dict(e0=e0,a0=A,frontier=f,k=k,N=2**k,upper=str(U),gap=float(2-U)),indent=2))
