from collections import Counter
from math import gcd
import json
from pathlib import Path
known={}
for line in Path('windows.log').read_text().splitlines():
 v=json.loads(line)
 if isinstance(v,list) and v[0]==5:
  a,b,c,seed,n,d=v; assert n==d
  known[b,c]=v
assert len(known)==737
active=[]; rank=[]; count=Counter(); normal=Counter()
for b in range(5,41):
 L=b+3
 for c in range(b+1,4*(b-1)):
  R=(5*b*c+L+c-1)//(L+c); E=5*b-R
  if c<=L+4: count['early']+=1; continue
  if E<=2*b: count['seam']+=1; continue
  count['active']+=1
  t=c-L; f=E-L
  j=max(i for i in range(1,6) if i*(L-i+1)<=E)
  assert j<5
  # Exhaust the numerically possible baseline_sieve gates in this strict active slice.
  parity_budget=E<=j*L
  assert 2*b<=(5*t-1)*(6+t)
  assert not (R==(5*(2*b+t)+3)//4 and b>=3*t+8)
  assert 250*(E-b)>19*b
  if f<=9:
   route='normal'; normal[b,c]+=1
  elif parity_budget: route='canonical'
  elif R%5==0: route='divisible'
  else: route='certificate'
  assert (route=='certificate')==((b,c) in known)
  active.append((b,c,R,route))
  count[route]+=1
  if route=='certificate': rank.append((b,c,R))
ends={}
for b,c,R,route in active: ends[b,R]=(c,route)
use=[(b,c,R) for (b,R),(c,route) in sorted(ends.items()) if route=='certificate']
for b,c,R in rank:
 d,route=ends[b,R]
 assert d>=c and d<4*(b-1) and route=='certificate'
assert count=={'early':252,'seam':1743,'active':255,'normal':1,'canonical':72,'divisible':34,'certificate':148}
print(dict(count))
print('unique active fixed-R groups',len(ends))
print('endpoint certificates',len(use))
print('one normal gate',dict(normal))
Path('RANK-REQUESTS.json').write_text(json.dumps([known[b,c] for b,c,R in use])+'\n')
