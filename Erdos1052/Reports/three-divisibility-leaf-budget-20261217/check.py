from fractions import Fraction as F
from math import isqrt, prod
P=F(1024,705)
P5=P*F(10,9)/(1-(F(7,36)-F(1,10)-F(1,25)))
def D(qs):
 A=prod(F(q,q-1) for q in qs); B=prod(F(q,q+1 if q%3==2 else q-1) for q in qs)
 return A+B/3-F(4,3)
def mult(qs,a):return (1+F(1,2**a))*prod(1+F(1,q*q) for q in qs)
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def finite(qs,B=65536):
 ms=[1]
 for q in qs:
  ns=[]
  for m in ms:
   while m<=B//2:ns.append(m);m*=q
  ms=ns
 total=F(1,3)+D(qs); used=F(0); cap=F(1); L=[]
 for m in ms:
  s=2*m
  while s<=B:
   if s>4 and s%3==2:
    used+=F(2,s)
    if s-1 not in qs and prime(s-1):cap*=F(s,s-2);L.append(s-1)
   s*=2
 tail=total-used
 assert 0<=tail<1
 return cap/(1-tail),len(L),tail
assert P5==F(204800,119991)<F(7,4)
assert P5*mult((5,),4)<2
# no 5 and two repeated primes: at least one is 2 mod 3.
# if 7 is present, exclude its pure leaf. Otherwise monotone by residue pattern.
for qs,pure in [((7,11),P/F(4,3)),((11,13),P),((11,17),P)]:
 c=pure/(1-D(qs))*mult(qs,4);assert c<2;print('generic',qs,float(c))
# q=5 plus q>=23 (2 mod3), or q>=31 (1 mod3).
for qs in [(5,23),(5,31)]:
 c=P5/(1-(D(qs)-D((5,))))*mult(qs,4);assert c<2;print('generic',qs,float(c))
# finite exceptional pair types; a=4 would force 17 among repeated bases.
for qs in [(5,7),(5,11),(5,13),(5,17),(5,19)]:
 a=4 if 17 in qs else 6
 c,k,t=finite(qs);v=c*mult(qs,a);assert v<2;print('finite',qs,'a>=',a,'leaves',k,'tail',float(t),'cap',float(v))
# one repeated base other than 5: q>=11, q=2 mod3.
assert P/(1-D((11,)))*mult((11,),4)<2
# no 3, a=2: 5 repeated, at most 3 odd components, each other base >=7.
assert F(5,4)*F(26,25)*F(8,7)**2<2
# arbitrarily many repeated bases: sum 1/q <= 2/15.
M=F(2,15); cap=P/(1-F(4,3)*M/(1-M))*F(17,16)/(1-M/5)
assert cap<2;print('moving support',cap,float(cap))
# 3-free source without 7; central interval a>=6, e>=2 (or e>=41).
C=P5/F(4,3);assert C<F(13,10)<F(4,3)/(1+F(1,64));assert C<F(4,3)/(1+F(1,25))
# last comparison actually e>=2 sufficient if C<1.282 and 4/3/1.04=1.28205
print('3-free without 7',C,float(C),'PASS')
# Bound the selected path starting at leaf 3 (ordinary, 5 excluded).
assert F(4,3)*F(12,11)*F(44,42)==F(32,21)
assert F(4,3)*F(24,22)<F(32,21)
assert F(32,21)*C*(1+F(1,64))*(1+F(1,125))<2
assert F(5,4)*F(4,3)*F(126,125)*F(8,7)<2
print('7 forced in single repeated 5, e>=2: PASS')
