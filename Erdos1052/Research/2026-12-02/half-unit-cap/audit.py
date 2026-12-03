"""Exact finite prefix certificates with unconditional geometric tails. Python stdlib."""
from fractions import Fraction as F
from math import prod
import json
from gap import solve as half
from global_gap import solve as full
x=F(1,2**11)
L=F(5,4)/(1+x+x*x/2)
H=F(5,4)/(1-x)
R=F(2,1)/(1+F(1,2**46))/(1+F(1,5**41))
HC=[('no7',[7],[],1),('has103',[],[103],1),('has13_no79',[79],[13],1),('no19',[13,19,79],[],1),('no31',[13,31,79],[],1),('pure',[],[],0)]
GC=[('odd_no103',[103],None,[3]),('b4_absence_noexception',[13,37,61],None,[3,79,157,313]),('b4_absence_beta11',[13,37,61],11,[79,157,313])]
rows={}
for name,forb,req,budget in HC:
 r=half(forb,req,budget);assert r['hits']==0
 assert F(r['maxbelow'])<L
 assert r['minabove'] is None or F(r['minabove'])>H
 rows[name]=r
fullrows={}
for name,forb,beta,fixed in GC:
 r=full(forb,beta,fixed);u=F(r['U'])
 cap=u*(F(9,8) if name=='b4_absence_noexception' else 1)
 assert cap<R
 r['cap']=str(cap);fullrows[name]=r
base=prod(F(p+1,p) for p in [7,19,31]);assert base*F(38,37)>H and base*F(62,61)>H
assert 5**21>=2**48 and 5**21<2**49
print(json.dumps(dict(status='HALF_ONE_EXACT_ENVELOPES_ACCEPTED',L=str(L),H=str(H),R=str(R),halves=rows,global_forests=fullrows,packings=sum(r['packings'] for r in rows.values()),half_primes_base=str(base)),indent=2,sort_keys=True))
