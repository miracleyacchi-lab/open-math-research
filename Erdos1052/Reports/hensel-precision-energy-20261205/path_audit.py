# Independent mixed-radix and exceptional-zero repair tests.
from math import gcd, prod
from fractions import Fraction
from functools import lru_cache
import json, random
import sympy as s
z=s.Symbol('z'); rng=random.Random(20261205)
@lru_cache(None)
def tree(p,b):
 f=s.factorint(p+1);h=int(f.pop(b,0));w=int(f.pop(7-b,0))
 if any(v!=1 for v in f.values()):raise ValueError
 return (p,h,w,tuple(tree(int(c),b) for c in sorted(f)))
def flat(t):
 yield t
 for c in t[3]:yield from flat(c)
def pol(t,b,ks):
 p,h,w,cs=t;k=next(ks);u=s.Poly(b**h*(7-b)**w,z)
 for c in cs:u*=pol(c,b,ks)
 return u-s.Poly(z**k,z)
def paths(t,anc=()):
 if not t[3]: yield anc+(t,)
 else:
  for c in t[3]:yield from paths(c,anc+(t,))
def cost(path):
 return max([path[-1][0]]+[(u[0]+1)//v[0] for u,v in zip(path,path[1:])])
def digit_weights(path):
 ratios=[(u[0]+1)//v[0] for u,v in zip(path,path[1:])]
 weights=[1]
 for r in ratios:weights.append(weights[-1]*r)
 return ratios,weights
def digits(value,path):
 ratios,A=digit_weights(path);vals=[];r=value
 for m in ratios:
  r,d=divmod(r,m);vals.append(d)
 vals.append(r)
 assert sum(a*d for a,d in zip(A,vals))==value
 assert all(0<=v<m for v,m in zip(vals,ratios+[path[-1][0]]))
 return vals
C=dict(local_trees=0,paths=0,representations=0,lift_profiles=0,exact_lift_resultants=0,nonzero_repairs=0,synthetic_zeros=0,actual_tree_zeros=0,full_forest_examples=0)
for b in (2,5):
 for p0 in s.primerange(3,1200):
  p=int(p0)
  if p in (2,5):continue
  o=int(s.n_order(b,p))
  if o%2 or o>140:continue
  n=o//2
  if pow(b,n,p*p)==p*p-1:continue
  try:t=tree(p,b)
  except ValueError:continue
  v=list(flat(t));ls=[u[0] for u in v]
  if len(ls)!=len(set(ls)) or prod(u+1 for u in ls)>=2*prod(ls):continue
  C['local_trees']+=1
  for path in paths(t):
   C['paths']+=1
   A=digit_weights(path)[1];assert A[-1]*path[-1][0]>=p
   for j in sorted(set([0,p-1,p//2]+[rng.randrange(p) for _ in range(8)])):
    digits(j,path);C['representations']+=1
   q=cost(path)
   while gcd(q,n*p)!=1:q+=1
   # exact lift via derivative; q can exceed cap but skip actual resultant at large degree.
   r=(-q*pow((b**n+1)//p,-1,p))%p
   ds=digits(r,path);mp={u[0]:d for u,d in zip(path,ds)}
   ks=tuple(mp.get(u[0],0) for u in v)
   assert max(ks)<q
   P=pol(t,b,iter(ks));assert P.diff().eval(1)==-r and P.eval(1)==p
   alpha=(1-p*((b**n+1)//p)*pow(q,-1,p))%(p*p)
   assert (pow(alpha,q,p*p)+pow(b,n,p*p))%(p*p)==0
   assert int(P.eval(alpha))%(p*p)==0
   C['lift_profiles']+=1
   if q<=24:
    T=s.Poly(z**q+b**n,z);R=int(s.resultant(T,P));assert R and R%(p*p)==0
    C['exact_lift_resultants']+=1
  # selected factor zero-repair search on small independent marks.
  for q in (2,3,4,5,6,8):
   T=s.Poly(z**q+b**n,z)
   for U,_ in s.factor_list(T)[1]:
    if int(U.eval(1))%p:continue
    # Fix lower marks 0; scan root exponents to q+1.  Test exact repair if a zero occurs.
    bad=[]
    for k in range(q+2):
     P=pol(t,b,iter([k]+[0]*(len(v)-1)))
     if P.rem(U).is_zero:
      bad.append(k);C['actual_tree_zeros']+=1
      P1=pol(t,b,iter([k+1]+[0]*(len(v)-1)))
      R=abs(int(s.resultant(U,P1)));assert R==abs(int(U.nth(0)))**k*p
      C['nonzero_repairs']+=1
    assert len(bad)<=1
# Generic polynomial fixtures: A=Z^k+U*C, always zero at k. Not actual prime trees.
for b,n,q in [(2,6,4),(2,5,3),(5,9,6),(2,10,8),(5,8,5)]:
 for U,_ in s.factor_list(s.Poly(z**q+b**n,z))[1]:
  for k in range(5):
   A=s.Poly(z**k,z)+U*s.Poly(1+z,z);P=A-s.Poly(z**k,z);assert P.rem(U).is_zero
   C['synthetic_zeros']+=1
   for j in (k+1,k+2):
    R=abs(int(s.resultant(U,A-s.Poly(z**j,z))));assert R>0
    if j==k+1: assert R==abs(int(U.nth(0)))**k*abs(int(U.eval(1)))
    C['nonzero_repairs']+=1
# Full exact E controls (not H2) with both sources and actual source root product.
for a,e,ls in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,13,19,37,73,109,157,313])]:
 if (2**a+1)*(5**e+1)*prod(p+1 for p in ls)==2**(a+1)*5**e*prod(ls):C['full_forest_examples']+=1
print(json.dumps(C,sort_keys=True,indent=2))
