"""Independent trial division, explicit descendant/leaf sets, reverse leaf traversal,
exact Fraction products and h-major tail formula. No import of the generator."""
import json
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
B=10000
j=json.load(open('verification.json'))

def isprime(n):
 return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def fac(n):
 a=[]
 for d in range(2,isqrt(n)+1):
  while n%d==0:a.append(d);n//=d
  if d*d>n:break
 if n>1:a.append(n)
 return a

def closures(forbid,fixed=(),beta=None,budget=None):
 forbid=set(forbid)|set(fixed);cl={};leaves=set()
 for p in range(3,B+1,2):
  if p in forbid or p==5 or not isprime(p):continue
  if budget is not None:
   if p%3!=1:continue
  elif p not in (3,beta) and p%3!=1:continue
  fs=fac(p+1);t=fs.count(5);ch=[q for q in fs if q not in (2,5)]
  if len(set(ch))!=len(ch) or any(q not in cl for q in ch):continue
  S={p};L=set()
  for q in ch:
   C,E,w=cl[q]
   if S&C:break
   S|=C;L|=E;t+=w
  else:
   if budget is not None and t>budget:continue
   if not ch:L={p};leaves.add(p)
   cl[p]=(frozenset(S),frozenset(L),t)
 return cl,frozenset(leaves)

def val(S):return prod((F(p+1,p) for p in S),start=F(1))
# For bounded t use direct minimum h and geometric series, checked against
# a finite h prefix plus its exact remainder in the unbounded-h direction.
def bounded_tail(t):
 assert t in (0,1)
 s=F(0)
 for h in range(1,33):
  if (h+t)%2 and 2**h*5**t>B+1:s+=F(2,2**h*5**t)
 h=33 if t==0 else 34
 assert 2**h*5**t>B+1
 return s+F(2,2**h*5**t)*F(4,3)
# Unrestricted smooth tail: h-major geometric t summation, then h tail.
def all_tail():
 s=F(0);H=16
 for h in range(1,H+1):
  t=0 if h%2 else 1
  while 2**h*5**t<=B+1:t+=2
  s+=F(2,2**h*5**t)*F(25,24)
 for h in (H+1,H+2):
  t=0 if h%2 else 1
  assert 2**h*5**t>B+1
  s+=F(2,2**h*5**t)*F(25,24)*F(4,3)
 return s

def halfcheck(row):
 cl,leaves=closures(row['forbidden'],budget=row['budget']);assert len(cl)==row['vertices'] and sorted(leaves)==row['leaves']
 by={l:[] for l in leaves}
 for p,(S,E,t) in cl.items():
  f=val(S)
  for l in E:by[l].append((S,E,t,f))
 T=F(5,4);K=F(B+2,B);n=0;mx=F(0);mn=None;hits=0
 def rec(L,used,S,r,f):
  nonlocal n,mx,mn,hits
  if L:
   l=max(L);rec(L-{l},used,S,r,f)
   for C,E,t,g in by[l]:
    if E<=L and used+t<=row['budget']:
     assert not S&C
     rec(L-E,used+t,S|C,r+1,f*g)
   return
  if not set(row['required'])<=S:return
  n+=1;assert f!=T
  if f>T:mn=f if mn is None else min(mn,f)
  else:
   U=f*K**r/(1-bounded_tail(0)-(bounded_tail(1) if used<row['budget'] else 0))
   if U>=T:hits+=1
   else:mx=max(mx,U)
 rec(leaves,0,frozenset(),0,F(1))
 assert n==row['packings'] and hits==row['hits']==0 and str(mx)==row['maxbelow'] and (str(mn) if mn is not None else None)==row['minabove']
 assert mx<F(j['L']) and (mn is None or mn>F(j['H']))
 return n

spec={'odd_no103':(None,{3}),'b4_absence_noexception':(None,{3,79,157,313}),'b4_absence_beta11':(11,{79,157,313})}
def fullcheck(name,row):
 beta,fixed=spec[name];cl,L=closures(row['forbidden'],fixed,beta);assert len(cl)==row['vertices'] and sorted(L)==row['leaves']
 # Independent iterative 0/1 packing over explicit leaf sets, all choices,
 # not quotient by masks and not the generator recurrence.
 dp={(frozenset(),False):F(1)};K=F(B+2,B)
 for p,(S,E,t) in cl.items():
  w=val(S)*K
  for (used,b),v in list(dp.items()):
   if E&used:continue
   k=(used|E,b or beta in S);dp[k]=max(dp.get(k,F(0)),v*w)
 best=max(v for (used,b),v in dp.items() if beta is None or b)
 U=best*val(fixed)/(1-all_tail());assert U==F(row['U'])
 cap=U*(F(9,8) if name=='b4_absence_noexception' else 1);assert cap==F(row['cap']) and cap<F(j['R'])
 return len(dp)

counts={name:halfcheck(row) for name,row in j['halves'].items()}
states={name:fullcheck(name,row) for name,row in j['global_forests'].items()}
x=F(1,2**11);assert F(j['L'])==F(5,4)/(1+x+x*x/2) and F(j['H'])==F(5,4)/(1-x)
assert F(j['R'])==2/(1+F(1,2**46))/(1+F(1,5**41))
base=val({7,19,31});assert base==F(j['half_primes_base']) and base*F(38,37)>F(j['H']) and base*F(62,61)>F(j['H'])
assert 2**48<=5**21<2**49
print(json.dumps({'status':'INDEPENDENT_HALF_ONE_GLOBAL_CERTIFICATES_ACCEPTED','packings':counts,'packing_states':states,'total_packings':sum(counts.values())},indent=2,sort_keys=True))
