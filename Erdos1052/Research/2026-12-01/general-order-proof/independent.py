#!/usr/bin/env python3
"""Independent modular and path audit (no use of verify.py)."""
import json
from pathlib import Path
R=Path(__file__).resolve().parent
D=json.loads((R/'certificates.json').read_text())['samples']
B=json.loads((R/'complete_valuation_certificates.json').read_text())['cases']

# Explicit representatives of infinitely many possible cofactor choices.
# This independently tests polynomial divisibility, not merely 2^n = 1.
rep=0
for row in D+B:
 q=row['q'];w=row['w'];t=row['t'];v=row['v']
 for c in (1,5,7,11,13,17,19,23,29,31,37,41):
  if c%2==0 or c%3==0:continue
  if row['case']=='even':
   k=2**v*3**w*t*c
   x=pow(2,k,q)
   assert (x*x-x+1)%q==0,(row,k)
  else:
   k=3**w*t*c
   if k%4!=1:continue
   x=pow(2,k,q)
   assert (x*x+x+1)%q==0,(row,k)
  rep+=1
 # Inspect obstruction via direct integer divisions, independently from
 # the first verifier's factoring/sieve code.
 if row in D:
  r=row['r']
  if row['obstruction']=='bad':
   assert (q+1)%r==0 and r%3==2 and r not in (2,5)
  elif row['obstruction']=='square':
   assert (q+1)%(r*r)==0 and r not in (2,5)
 else:
  if row['obstruction']=='bad':
   path=row['paths'][0]
   assert all((a+1)%b==0 for a,b in zip(path[:-1],path[1:]))
   assert path[-1]%3==2 and path[-1] not in (2,5)
  elif row['obstruction']=='square':
   path=row['paths'][0]
   assert all((a+1)%b==0 for a,b in zip(path[:-1],path[1:]))
   assert (path[-2]+1)%(path[-1]*path[-1])==0
  elif row['obstruction']=='collision':
   x,y=row['paths']
   assert x[-1]==y[-1] and x[-2]!=y[-2]
   assert all((a+1)%b==0 for path in (x,y) for a,b in zip(path[:-1],path[1:]))

assert rep>1000
print('INDEPENDENT_POLYNOMIAL_AND_PATH_TESTS_ACCEPTED',rep)
print('CERTIFICATE_ITEMS',len(D)+len(B))
