"""Exact arithmetic regression, not a proof of a UPN or the infinite theorem."""
import itertools as it
import math
from sympy import primerange, n_order

def step(s, n, d0, d1):
    for c in bin(n)[2:]: s=(d0,d1)[int(c)][s]
    return s
def numeric(ds,b):
    x=0
    for d in ds:x=x*b+d
    return x
def block(q,k,ds):
    w=[q]
    for _ in range(k):w=[d[s] for s in w for d in ds]
    return w

counts=dict(blocks=0,prefixes=0,injectivity=0,cycles=0)
for D in (2,3):
 for d0 in it.permutations(range(D)):
  if d0[0]!=0:continue
  for d1 in it.permutations(range(D)):
   for out in it.product((0,1),repeat=D):
    t=1
    while step(0,t,d0,d1)!=0:t=2*t+1
    for b in (2,4,6,10):
     for k in range(1,5):
      B=b**(2**k)
      F=[numeric((out[s] for s in block(q,k,(d0,d1))),b) for q in range(D)]
      Fn=[numeric((out[s] for s in block(q,k+1,(d0,d1))),b) for q in range(D)]
      assert Fn==[B*F[d0[q]]+F[d1[q]] for q in range(D)];counts['blocks']+=1
      for r in range(min(4,2**k)):
       H=t*2**k+r
       V=numeric((out[step(0,n,d0,d1)] for n in range(r+1)),b)
       A=numeric((out[step(0,n,d0,d1)] for n in range(H+1)),b)
       u=0
       for n in range(t):u=u*B+F[step(0,n,d0,d1)]
       assert A==b**(r+1)*u+V;counts['prefixes']+=1
# Check the permutation pencil and joint finite-state return for selected small primes.
for p in primerange(5,60):
 p=int(p)
 for b in (2,4,6,10):
  if math.gcd(p,b)!=1:continue
  B=pow(b,2,p);order=int(n_order(B,p))
  if order%2==0 or order<=2:continue
  for d0 in ((0,1),(1,0)):
   for d1 in ((0,1),(1,0)):
    image={((B*x[d0[0]]+x[d1[0]])%p,(B*x[d0[1]]+x[d1[1]])%p) for x in it.product(range(p),repeat=2)}
    assert len(image)==p*p;counts['injectivity']+=1
    F=tuple((b*d0[q]+d1[q])%p for q in range(2));initial=(B,F);state=initial;seen=set()
    while state not in seen:
     seen.add(state);v,x=state
     state=(v*v%p,tuple((v*x[d0[q]]+x[d1[q]])%p for q in range(2)))
    assert state==initial;counts['cycles']+=1
print(counts)
