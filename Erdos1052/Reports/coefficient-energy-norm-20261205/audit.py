from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from math import gcd,prod
import sympy as s
import json,random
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
def H(t):return t[1]+sum(H(c) for c in t[3])
@lru_cache(None)
def W(t):return t[2]+sum(W(c) for c in t[3])
def vp(c,b):
 assert c
 i=0
 while c%b==0:c//=b;i+=1
 return i
@lru_cache(None)
def ram(m,t):return sum(int(v)*int(s.mobius(m//int(v))) for v in s.divisors(gcd(m,t)))
@lru_cache(None)
def source(b,n,q,m):
 g=gcd(n,q);n0=n//g;q0=q//g;ph=s.Poly(s.cyclotomic_poly(m,z),z);f=ph.degree()
 U=s.Poly.from_dict({(q0*(f-i),):int(c)*b**(n0*i) for i,c in enumerate(ph.all_coeffs()) if c},z)
 assert s.Poly(z**q+b**n,z).rem(U).is_zero
 return U,f,q0,sum(abs(int(c)) for c in ph.all_coeffs())
def build(t,b,ks):
 p,h,w,ch=t;k=next(ks);cc=[build(c,b,ks) for c in ch];P=s.Poly(b**h*(7-b)**w,z)
 for v in cc:P*=v[0]
 P-=s.Poly(z**k,z)
 assert P.eval(1)==p
 return P,k,cc

def positive_and_D(t,data,b,L):
 P,k,cc=data
 vals=[positive_and_D(c,v,b,L) for c,v in zip(t[3],cc)]
 D=max(0,H(t)-L*k,sum(v[1] for v in vals))
 return P.eval(b**L)>0 and all(v[0] for v in vals),D

def sign_at(P,b,n,q):
 g=gcd(n,q);m=q//g;N=b**(n//g);P=P.rem(s.Poly(z**m-N,z))
 if P.is_zero:return 0
 ts=[(j[0],F(c)) for j,c in P.terms()];k,exact=s.integer_nthroot(N,m)
 if exact:
  a=sum(c*int(k)**r for r,c in ts);return (a>0)-(a<0)
 lo=F(int(k));hi=lo+1
 for _ in range(10000):
  low=sum(c*(lo if c>=0 else hi)**r for r,c in ts)
  high=sum(c*(hi if c>=0 else lo)**r for r,c in ts)
  if low>0:return 1
  if high<0:return -1
  mid=(lo+hi)/2
  if mid**m<N:lo=mid
  else:hi=mid
 raise RuntimeError('sign separation not reached')

def energy(P,U,m,f,q0,b,n,q):
 # Exact polynomial for f times mean squared magnitude on the roots of U.
 P=P.rem(U);ts=[(r[0],int(c)) for r,c in P.terms()]
 assert ts
 B=min(q*vp(c,b)+n*r for r,c in ts)
 E={}
 for r,c in ts:
  for u,v in ts:
   if (r-u)%q0==0:
    k=r+u;E[k]=E.get(k,0)+c*v*ram(m,(r-u)//q0)
 S=s.Poly.from_dict({(k,):v for k,v in E.items() if v},z)
 return P,S,B

def check(P,b,n,q,m,actual_p,check_full):
 U,f,q0,Bm=source(b,n,q,m);d=U.degree();R=abs(int(s.resultant(U,P)))
 assert R>0 and U.eval(1)%actual_p==0 and R%actual_p==0
 Q,S,B=energy(P,U,m,f,q0,b,n,q)
 v=(d*B+q-1)//q
 assert R%b**v==0 and (R//b**v)%actual_p==0
 # Weighted mean-square bound, exactly via rational isolating interval (including equality).
 # Avoid raising polynomials with huge degree at aligned scales.
 if n%q==0:
  E=F(S.eval(b**(n//q)),f);assert E>0 and E**d>=R**2
  bound=E**d / b**(2*v)
 else:
  assert sign_at(S,b,n,q)>0
  g=gcd(n,q);rootpoly=s.Poly(z**(q//g)-b**(n//g),z)
  # modular exponentiation in Q[x]/(x^q0-beta^n0)
  acc=s.Poly(1,z);a=S.rem(rootpoly);i=d
  while i:
   if i%2:acc=(acc*a).rem(rootpoly)
   a=(a*a).rem(rootpoly);i//=2
  assert sign_at(acc-s.Poly(f**d*R**2,z),b,n,q)>=0
  bound=None
 if check_full:
  T=s.Poly(z**q+b**n,z);Rf=abs(int(s.resultant(T,P)));assert Rf>0 and Rf%actual_p==0
  Q=P.rem(T);ts=[(u[0],int(c)) for u,c in Q.terms()];Bf=min(q*vp(c,b)+n*r for r,c in ts)
  assert Rf%b**Bf==0
  if gcd(n,q)==1:assert vp(Rf,b)==Bf
  Sfull=s.Poly.from_dict({(2*r,):c*c for r,c in ts},z)
  if n%q==0:assert Sfull.eval(b**(n//q))**q>=Rf**2
  else:
   g=gcd(n,q);rp=s.Poly(z**(q//g)-b**(n//g),z);a=Sfull.rem(rp);acc=s.Poly(1,z);i=q
   while i:
    if i%2:acc=(acc*a).rem(rp)
    a=(a*a).rem(rp);i//=2
   assert sign_at(acc-s.Poly(Rf**2,z),b,n,q)>=0
 return bound,Bm,d,Q,S,v

def candidates(b):
 for p0 in s.primerange(3,1800):
  p=int(p0)
  if p in (2,5):continue
  o=int(s.n_order(b,p))
  if o%2 or o>240:continue
  try:t=tree(p,b)
  except ValueError:continue
  ps=[v[0] for v in nodes(t)]
  if len(ps)!=len(set(ps)) or len(ps)>6 or prod(v+1 for v in ps)>=2*prod(ps):continue
  if b==2 and t[2]==0:continue
  yield p,o,t

def k_range(p,x,q):
 k=0
 while x**k<p+1 and k<q:k+=1
 return range(min(k+1,q+1))
rng=random.Random(1052)
C=dict(local_trees=0,binary_trees=0,five_trees=0,aligned_scales=0,aligned_selected=0,full_norm_checks=0,nonpositive_cases=0,strict_energy_improved_scales=0,nonpositive_winner_scales=0,strict_vs_positive_energy=0,fractional_scales=0,fractional_selected=0,coprime_exact_valuation=0)
examples=[]
for b in (2,5):
 for p,o,t in candidates(b):
  n=o//2;ns=list(nodes(t));C['local_trees']+=1;C['binary_trees' if b==2 else 'five_trees']+=1
  for L in map(int,s.divisors(n)):
   q=n//L
   if q>18 or q<2:continue
   ranges=[k_range(v[0],b**L,q) for v in ns]
   if prod(map(len,ranges))>1200:continue
   m=o//gcd(o,L);C['aligned_scales']+=1
   oldbest=None;newbest=None;posenergy=None;win=None
   for ks in product(*ranges):
    data=build(t,b,iter(ks));P=data[0];positive,D=positive_and_D(t,data,b,L)
    # skip no tests only for time? every assignment checked
    full=(C['aligned_selected']%5==0)
    bound,Bm,d,Q,S,v=check(P,b,n,q,m,p,full)
    C['aligned_selected']+=1;C['full_norm_checks']+=int(full)
    if full and gcd(n,q)==1:C['coprime_exact_valuation']+=1
    if positive:
     disk=F(int(P.nth(0))**(2*d)*Bm**(2*P.degree()),b**(2*d*(H(t)-D)))
     oldbest=disk if oldbest is None else min(oldbest,disk)
     posenergy=bound if posenergy is None else min(posenergy,bound)
    else:C['nonpositive_cases']+=1
    if newbest is None or bound<newbest:newbest=bound;win=(ks,positive,P,Q,S,v)
   assert oldbest is not None
   if newbest<oldbest:C['strict_energy_improved_scales']+=1
   if newbest<posenergy:
    C['strict_vs_positive_energy']+=1
    assert not win[1]
   if not win[1]:
    C['nonpositive_winner_scales']+=1
    if newbest<oldbest and newbest<posenergy and len(examples)<6:
     ks,pos,P,Q,S,v=win
     examples.append(dict(b=b,p=p,n=n,q=q,L=L,m=m,k=list(ks),P=str(P.as_expr()),rem=str(Q.as_expr()),fS=str(S.as_expr()),valuation=v,old_bound_squared=str(oldbest),positive_energy_bound_squared=str(posenergy),new_bound_squared=str(newbest)))
  for q in (2,3,4,5,7):
   if n%q==0:continue
   C['fractional_scales']+=1;m=o//gcd(o,n//gcd(n,q))
   for _ in range(4):
    ks=[rng.randrange(0,q+1) for v in ns];P=build(t,b,iter(ks))[0]
    check(P,b,n,q,m,p,True);C['fractional_selected']+=1;C['full_norm_checks']+=1
    if gcd(n,q)==1:C['coprime_exact_valuation']+=1
print(json.dumps(dict(counts=C,examples=examples),indent=2,sort_keys=True))
