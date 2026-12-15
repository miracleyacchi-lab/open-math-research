from fractions import Fraction as F
from sympy import factorint, n_order
from math import prod, gcd
n=0; classes=0; quotients=0
for b in range(2,9):
 for d in range(1,16,2):
  fs=factorint(b**d+1); groups={}
  for p in fs:
   if p==2: continue
   o=int(n_order(b,p)); assert o%2==0 and d%(o//2)==0
   k=o//2; groups.setdefault(k,[]).append(int(p))
  for k,ps in groups.items():
   ps.sort(); N=len(ps)
   assert (b**k+1)%prod(ps)==0
   assert all((p-1)%(2*k)==0 and p>=2*k*j+1 for j,p in enumerate(ps,1))
   assert sum(F(1,p) for p in ps)<=sum(F(1,2*k*j) for j in range(1,N+1))
   classes+=1
  assert sum(len(v) for v in groups.values())==len(fs)-(2 in fs)
  n+=1
for b in range(2,9):
 for r in [11,13,17,19,23]:
  prev=b+1
  for i in range(1,3):
   q=sum((-1)**j*pow(prev-1,r-1-j) for j in range(r))
   assert q>1 and q%prev==r%prev and gcd(q,prev)==1
   quotients+=1
   prev*=q
print(f'PASS expressions={n} order_classes={classes} prime_power_quotients={quotients}')
