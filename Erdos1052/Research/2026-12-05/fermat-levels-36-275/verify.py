"""Verify the compressed exact certificates using only Python's standard library.
Run normally (not python -O); no factorization or probable-prime tests are used.
"""
import base64, gzip, hashlib, json, pathlib
from math import gcd,isqrt
from functools import lru_cache
D=pathlib.Path(__file__).resolve().parent
assert __debug__, "Do not use python -O"
raw=gzip.decompress(base64.b64decode((D/'certificates.json.gz.b64').read_text().strip(),validate=True))
assert hashlib.sha256(raw).hexdigest()=="7ae75da97a7b12df69150845e68ac8f46b02200f0ea92521f96f05304d3f2fc9"
J=json.loads(raw); C={int(p):rows for p,rows in J['certificates'].items()}
@lru_cache(None)
def prime(n):
 assert n>=2 and n in C, ('missing certificate',n)
 rows=C[n]
 if not rows:
  assert n<=10**8 and all(n%d for d in range(2,isqrt(n)+1)), ('trial',n)
  return True
 seen=set();F=1
 for q,v,w in rows:
  q=int(q); assert 2<=q<n and q not in seen and v>=1 and 1<w<n
  seen.add(q);assert prime(q);F*=q**v
  assert (n-1)%q==0 and pow(w,n-1,n)==1 and gcd(pow(w,(n-1)//q,n)-1,n)==1,('Pocklington',n,q)
 assert (n-1)%F==0 and F*F>n,('size',n,F)
 return True
levels=set();squares=collisions=source_collisions=edges=roots=0
for c in J['cases']:
 k=c['k'];assert k>32 and k not in levels;levels.add(k)
 known=set();rset=set(map(int,c['roots']));assert len(rset)==len(c['roots']) and rset
 for p in rset:
  assert p not in (2,5) and prime(p) and pow(2,2**k,p)==p-1,('root',k,p)
  known.add(p);roots+=1
 for ps,qs in c['edges']:
  p,q=int(ps),int(qs)
  assert p in known and q not in (2,5) and prime(q) and (p+1)%q==0,('edge',k,p,q)
  known.add(q);edges+=1
 q=int(c['q']);P=list(map(int,c['parents']));assert q not in (2,5) and prime(q)
 assert len(P)==len(set(P)) and all(p==0 or p in known for p in P)
 if len(P)==1:
  assert P[0]!=0 and (P[0]+1)%(q*q)==0;squares+=1
 else:
  assert len(P)>=2
  for p in P:
   assert (q in rset if p==0 else (p+1)%q==0)
  if 0 in P:source_collisions+=1
  else:collisions+=1
assert levels|set(J['unresolved'])==set(J['input_levels']) and not levels&set(J['unresolved'])
for p in C:assert prime(p)
assert len(levels)==66 and len(C)==143 and roots==69 and edges==69
assert squares==35 and collisions==31 and source_collisions==0
print('VERIFIED',len(levels),'classes; roots',roots,'edges',edges,'primes',len(C),'Pocklington',sum(bool(x) for x in C.values()),'squares',squares,'two-parent collisions',collisions,'source collisions',source_collisions)
print('excluded:',','.join(map(str,sorted(levels))))
print('unresolved tested:',J['unresolved'])
