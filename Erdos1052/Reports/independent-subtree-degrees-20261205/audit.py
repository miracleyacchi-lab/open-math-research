from functools import lru_cache
from itertools import product
from math import prod, gcd
import sympy as s
import json, random
z=s.Symbol('z')
@lru_cache(None)
def tree(p,b):
 f=s.factorint(p+1);h=int(f.pop(b,0));w=int(f.pop(7-b,0))
 if any(a!=1 for a in f.values()):raise ValueError
 return p,h,w,tuple(tree(int(c),b) for c in sorted(f))
def nodes(t):
 yield t
 for c in t[3]:yield from nodes(c)
@lru_cache(None)
def height(t):return t[1]+sum(height(c) for c in t[3])
@lru_cache(None)
def cross(t):return t[2]+sum(cross(c) for c in t[3])
# k is an independent degree at a vertex, not necessarily >= sum of child k.
# state: k, value at x, D (unscaled), K antichain degree bound, constant, P, old admissibility
@lru_cache(None)
def states(t,b,L):
 p,h,w,ch=t;x=b**L;M=b**h*(7-b)**w;H=height(t);W=cross(t);out=[]
 for cc in product(*(states(c,b,L) for c in ch)):
  U=s.Poly(M,z)
  for c in cc:U*=c[5]
  v=M*prod(c[1] for c in cc);k=0
  while x**k<v:
   P=U-s.Poly(z**k,z);val=v-x**k;C=int(P.nth(0));D=max(0,H-L*k,sum(c[2] for c in cc));K=max(k,sum(c[3] for c in cc));old=all(c[6] for c in cc) and k>=sum(c[0] for c in cc)
   assert val==P.eval(x)>0 and P.eval(1)==p and 0<C<=b**H*(7-b)**W
   assert P.degree()<=K and x**K < b**H*(7-b)**W
   assert 0<=D<=H
   out.append((k,val,D,K,C,P,old));k+=1
 return tuple(out)
@lru_cache(None)
def cyc(b,L,m):
 ph=s.Poly(s.cyclotomic_poly(m,z),z);d=ph.degree();x=b**L;B=sum(abs(int(a)) for a in ph.all_coeffs())
 return s.Poly.from_dict({(d-i,):int(a)*x**i for i,a in enumerate(ph.all_coeffs())},z),B
stats=dict(trees=0,scales=0,states=0,old_states=0,new_only=0,strict_improvements=0,improved_D_at_same_K=0,degree_bound_checks=0,zero_D_checks=0)
examples=[]
for b in (2,5):
 for p0 in s.primerange(3,1100):
  p=int(p0)
  if p in (2,5):continue
  o=int(s.n_order(b,p))
  if o%2 or o>140:continue
  try:t=tree(p,b)
  except ValueError:continue
  ps=[u[0] for u in nodes(t)]
  if len(ps)!=len(set(ps)) or prod(v+1 for v in ps)>=2*prod(ps):continue
  stats['trees']+=1;n=o//2;H=height(t)
  for L0 in s.divisors(n):
   L=int(L0);q=n//L;x=b**L;m=o//gcd(o,L);V,B=cyc(b,L,m);d=V.degree();assert V.eval(1)%p==0
   S=states(t,b,L);stats['scales']+=1
   oldbest=None;newbest=None;best=None;old_byK={};new_byK={}
   for k,val,D,K,C,P,old in S:
    deg=P.degree();R=abs(int(s.resultant(V,P)));v=b**(d*(H-D));assert R>0 and R%v==0 and (R//v)%p==0
    # Exact rational bound, multiplying by forced beta-power.
    bound=C**d*B**deg;assert R<=bound and (R//v)*v<=bound
    from fractions import Fraction
    U=Fraction(bound,v)
    stats['states']+=1;stats['degree_bound_checks']+=1
    if old:
     stats['old_states']+=1;oldbest=U if oldbest is None else min(oldbest,U);old_byK[K]=min(old_byK.get(K,H),D)
    else:stats['new_only']+=1
    new_byK[K]=min(new_byK.get(K,H),D)
    if newbest is None or U<newbest:newbest=U;best=(k,val,D,K,C,P,old)
   assert oldbest is not None and newbest<=oldbest
   if newbest<oldbest:
    stats['strict_improvements']+=1
    if len(examples)<8:examples.append(dict(b=b,p=p,n=n,L=L,q=q,k=best[0],D=best[2],K=best[3],P=str(best[5].as_expr()),old=str(oldbest),new=str(newbest)))
   if any(K in old_byK and D<old_byK[K] for K,D in new_byK.items()):stats['improved_D_at_same_K']+=1
   # zero D iff all minimal ceilings are feasible, since evaluation monotone.
   def zero(u):
    p,h,w,ch=u;k=(height(u)+L-1)//L;vals=[zero(c) for c in ch]
    if any(v is None for v in vals):return None
    V=b**h*(7-b)**w*prod(vals)-x**k
    return V if V>0 else None
   assert (zero(t) is not None)==any(st[2]==0 for st in S)
   stats['zero_D_checks']+=1
print(json.dumps(dict(stats=stats,examples=examples),indent=2,sort_keys=True))
