#!/usr/bin/env python3
"""Exact rational constants for residue-restricted supplier forcing.
No primality assumption on labels surviving small-divisor tests."""
from fractions import Fraction as F
from math import isqrt,prod
import json
PS=tuple(p for p in range(3,1000,2) if all(p%d for d in range(2,isqrt(p)+1)))
def possible(p):return p>=3 and p!=5 and all(p==q or p%q for q in PS)
def upper_decimal(x,d=12):
 z=(x.numerator*10**d+x.denominator-1)//x.denominator
 return f'{z//10**d}.{z%10**d:0{d}d}'
# Sum all path reciprocal upper bounds over high-charge smooth leaves.
# h+w odd, w>=W. Separate the first 8 w-columns, first24 h per column.
def leaf(W):
 C=1/(1-F(1,5**W));z=F(0);count=0
 for w in range(W,W+8):
  h0=1+w%2
  for h in range(h0,h0+48,2):
   p=2**h*5**w-1
   if possible(p):z+=F(2,p-1);count+=1
  z+=2*C*F(1,2**(h0+48)*5**w)*F(4,3)
 w=W+8;c=F(2,3) if w%2==0 else F(1,3)
 z+=2*C*F(1,5**w)*(c+(1-c)/5)*F(25,24)
 return z,count
# Independent exact grouping of the same infinite tail by w parity.
def leaf_alt(W):
 z=F(0);count=0
 for hp in (0,1):
  w0=W+int((W+hp)%2!=1);h0=1 if hp else 2
  for w in range(w0,W+8,2):
   for h in range(h0,h0+48,2):
    x=2**h*5**w-1
    if not any(x%q==0 and q!=x for q in PS):z+=F(2,x-1);count+=1
   z+=F(8*5**W,3*(5**W-1)*2**(h0+48)*5**w)
  w1=w0+8
  z+=F(8*25*5**W,3*24*(5**W-1)*2**h0*5**w1)
 return z,count
# All high reciprocal mass in a forest of 3 and 1-mod3 primes.
# One path per low leaf contributes <=2/B. For high leaves use a
# conservative grid over all admissible (h,w), including all omitted tails.
def high(m):
 B=2**m;lo=1;z=F(0);w=0;factor=F(B+1,B-1)
 while 5**w<=B:
  h=1+w%2
  while 2**h*5**w-1<=B:
   p=2**h*5**w-1
   if p>5 and possible(p):lo+=1
   h+=2
  for j in range(12):
   p=2**(h+2*j)*5**w-1
   if possible(p):z+=F(2,p-1)
  z+=F(8,3*5**w*2**(h+24))*factor
  w+=1
 c=F(2,3) if w%2==0 else F(1,3)
 z+=2*F(1,5**w)*factor*(c+(1-c)/5)*F(25,24)
 return F(2*lo,B)+z,lo
# Alternate high tail: group by h parity (fix column parity), generate
# low h values by list rather than advancing the cutoff variable.
def high_alt(m):
 B=2**m;lo=1;z=F(0);factor=F(B+1,B-1)
 for parity in (0,1):
  h0=1+parity;w=parity
  while 5**w<=B:
   hs=[h for h in range(h0,m+3,2) if (2**h)*5**w<=B+1]
   lo+=sum(possible(2**h*5**w-1) and 2**h*5**w-1>5 for h in hs)
   h=h0+2*len(hs)
   z+=sum((F(2,2**j*5**w-2) for j in range(h,h+24,2) if possible(2**j*5**w-1)),F(0))
   z+=factor*F(8,3*5**w*2**(h+24))
   w+=2
  z+=factor*F(8*25,3*24*2**h0*5**w)
 return F(2*lo,B)+z,lo
# Pure Mersenne leaf mass without leaf3.
M=sum((F(2,2**h-2) for h in range(3,32,2) if all(h%d for d in range(2,isqrt(h)+1)) and possible(2**h-1)),F(0))+F(16,3*2**33)
assert leaf(1)==leaf_alt(1)
assert M+leaf(1)[0]<F(3,5)
# e^(3/5) <= 1+3/5+(3/5)^2/(2*(1-(3/5)/3)) = 73/40
assert 1+F(3,5)+F(3,5)**2/(2*(1-F(1,5)))==F(73,40)
T=F(2**19,2**18+1); A=1+F(1,5**41)
# UPN other repeated bases t=sum 1/(r-1); removed path mass zR=t+15t/[4(1-t)].
def other(t):return t+F(15,4)*t/(1-t)
def V(q):return F(q+1,q-1) if q else F(1)
Tother=F(1,2**24)
assert F(73,40)*V(65537)*A/((1-other(Tother))*(1-Tother**2))<T
rows=[]
# (low supplier cap k, separation gap exponent g, high-charge deletion W)
for k,g,W in ((0,3,2),(1,4,3),(3,7,4),(7,11,5)):
 l,c=leaf(W);assert (l,c)==leaf_alt(W)
 # No 3 child in the retained forest, sum of selected retained children<1/2.
 z=l+F(1,4 if W%2 else 2)/(5**W-1)
 if W==5:assert z<F(5,8*(5**5-1))
 vals=[]
 for name,q,m,t in [('single-five odd or high-dyadic',2**21+1,21,F(0)),('general small-other-mass',65537,24,Tother)]:
  tail,lo=high(m);assert (tail,lo)==high_alt(m)
  U=(2-F(1,2**g))*V(q)*A/((1-z-tail)*(1-other(t))*(1-t*t))
  assert U<T and z+tail<1
  vals.append({'case':name,'p_max':2**m,'low_leaf_candidates':lo,'high_tail_upper':upper_decimal(tail,15),'abundance_upper':upper_decimal(U,15),'strict_margin':upper_decimal(T-U,15)})
 rows.append({'k':k,'gap':g,'W':W,'high_charge_upper':upper_decimal(z,15),'required_count':k+1,'required_w_max':W-1,'cases':vals})
# a<=17 in single-five case: exact ordinary binary closure.
def factor(n):
 F0={};d=2
 while d*d<=n:
  while n%d==0:n//=d;F0[d]=F0.get(d,0)+1
  d+=1
 if n>1:F0[n]=1
 return F0
surv=[]
for a in range(1,18):
 d=factor(2**a+1);X=d.pop(5,0);H=0;P=set();Q=list(d.items())
 while Q:
  p,v=Q.pop()
  if p in P or p in (2,5) or v!=1:break
  P.add(p);d=factor(p+1);H+=d.pop(2,0);X+=d.pop(5,0);Q.extend(d.items())
 else:
  if X and H+(5**X).bit_length()-1==a:surv.append((a,X,H,sorted(P)))
assert surv==[(2,1,0,[]),(6,1,4,[7,13]),(10,2,6,[3,7,41])]
Q=2*5**7-1
assert F(4,3)*F(Q+1,Q)*A<F(8,5)
assert F(12,11)*F(14,13)*F(18,17)*F(Q+1,Q)*A<F(32,25)
assert [a for a in range(100) if pow(2,a,125)==124]==[50]
assert pow(2,100,125)==1 and pow(2,10,41)==40 and pow(2,50,101)==100
# Literal high-dyadic list and exact low-height budget.
excluded={2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32}
assert [j for j in range(2,33) if j not in excluded]==[20,24]
rank=[1,2,3,3,4,4,4,4];assert sum(rank)==25
assert 2+sum(rank)<41
print(json.dumps({'rows':rows,'binary_survivors_1_to_17':surv,'rank_caps':rank,'eight_supplier_total_cap':27,'no3_leaf_mass_upper':upper_decimal(M+leaf(1)[0],12),'other_t_bound':str(Tother),'target_a18':str(T)},sort_keys=True,indent=2))
