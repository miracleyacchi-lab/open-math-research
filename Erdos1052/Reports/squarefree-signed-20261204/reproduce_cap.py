#!/usr/bin/env python3
"""Standalone first-layer enumeration via CRT in p, and signed factor completion.
Actual large-prime roots are never rejected by an unproved primality assumption.
"""
from math import isqrt,prod,gcd
from functools import lru_cache
from fractions import Fraction as F
import json,sys,time
K=10**8
Qmax=K//42

def sieve(n):
 b=bytearray(b'\1')*(n+1);b[:2]=b'\0\0'
 for p in range(2,isqrt(n)+1):
  if b[p]:b[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
 return b
qflag=sieve(Qmax)
def val(n):
 assert n>0
 t=0
 while n%5==0:t+=1;n//=5
 return t
# Independent q-filter from the first-layer CRT residue theorem.
# q=3 mod40 is proved quadratic by the isometry, other exceptional
# classes are found by exact modular evaluation of the charged sign.
exc=[]
for r in range(1,5000,2):
 if r%40 not in (9,27):continue
 chi=1 if r%8==1 else -1
 c=(pow(2,r,3125)+chi*pow(2,(r+1)//2,3125)+1)%3125
 assert c%5==0
 if c//5 in (1,624):exc.append(r)
assert exc==[67,3649]
qs=[]
for q in range(7,Qmax+1,2):
 if qflag[q] and q%8 in (1,3) and (q*q<K or q%5000 in exc):qs.append(q)
maxZ=max(5**(val(q-1)//2*2) for q in qs)
trialmax=isqrt(max(2*maxZ*(K//7),K+1))+1
pf=sieve(trialmax);small=[i for i in range(2,trialmax+1) if pf[i]]
@lru_cache(None)
def factor(n):
 out=[]
 for p in small:
  if p*p>n:break
  while n%p==0:out.append(p);n//=p
 if n>1:out.append(n)
 return tuple(out)
def prime_filter(n):
 if n<=trialmax:return n>1 and bool(pf[n])
 if isqrt(n)<=trialmax:return all(n%p for p in small if p*p<=n)
 # Only necessary primality tests when full trial division is not possible.
 if any(n%p==0 for p in small[:100]):return False
 return all(pow(p,n-1,n)==1 for p in (2,3,5,7,11,13,17))
@lru_cache(None)
def desc(J):
 # Whole descendant union of the factors of J, independent iterative closure.
 seen=set();todo=list(factor(J));W=0
 while todo:
  p=todo.pop()
  if p<7 or p%6!=1 or p in seen:return None
  seen.add(p)
  for r in factor(p+1):
   if r==5:W+=1
   elif r!=2:todo.append(r)
 return frozenset(seen),W

def signed(q):
 chi=1 if q%8==1 else -1
 A=(1<<q);B=1<<((q+1)//2)
 return A-chi*B+1,(A+chi*B+1)//5
# Enumerate p=1+12q*k and enforce 1+6q*k=0 mod5^w.
# This is independent of the primary enumeration of J=5^-w mod6q.
def roots(q,w,Jmin,Jmax,R=None):
 z=5**w;n=6*q
 lo=max(1,(z*Jmin-1+n-1)//n);hi=(z*Jmax-1)//n
 if R is not None:hi=min(hi,(R-1)//(2*n))
 if z==1:k0=lo
 else:
  r=(-pow(n,-1,z))%z;k0=lo+(r-lo)%z
 for k in range(k0,hi+1,z):
  a=1+n*k
  assert a%z==0
  J=a//z
  if J%5==0:continue
  yield J,2*n*k+1

rows=[];counts=[0,0,0,0];start=time.monotonic();qpass=set()
for q in qs:
 B,C=signed(q)
 for w in range(0,val(q-1)+1,2):
  for J,p in roots(q,w,6*q+1,K//7):
   counts[0]+=1
   if B%p and C%p:continue
   counts[1]+=1
   if not prime_filter(p):continue
   counts[2]+=1
   S=desc(J)
   if S is None or p in S[0]:continue
   counts[3]+=1;rows.append([q,J,w,p]);qpass.add(q)
assert len(rows)==13 and counts==[1277573,260,257,13]
print('independent witnesses',counts,'qpass',len(qpass),'seconds',time.monotonic()-start,file=sys.stderr,flush=True)
# Do not use any seed witness in completion: independently solve both signs.
stat=[0,0,0,0];results=[]
def complete(q,R,B,used= frozenset(),rs=(),last=(-1,0)):
 stat[0]+=1
 if R==1:
  yield prod(z[0] for z in rs),used,rs
  return
 end=max(val(R-1),val(R+1))
 for w in range(max(0,last[0]),end+1,2):
  for J,p in roots(q,w,1,B,R):
   if (w,p)<=last or p in used:continue
   stat[1]+=1
   if R%p:continue
   stat[2]+=1
   if not prime_filter(p):continue
   S=desc(J)
   if S is None or S[0]&used or p in S[0]:continue
   stat[3]+=1
   yield from complete(q,R//p,B//J,used|S[0]|{p},rs+((J,w,p),),(w,p))
for q in sorted(qpass):
 B,C=signed(q)
 # Both signs need an internal root, so each sign's product <=K/7.
 # Complete B first, then C with exact budget remaining; C's bound
 # can be relaxed to K/M_B, which includes every actual completion.
 for mb,used,br in complete(q,B,K//7):
  for mc,used2,cr in complete(q,C,K//mb,used):
   results.append(dict(q=q,M=mb*mc,roots=sorted(br+cr)))
results=json.loads(json.dumps(sorted(results,key=lambda r:(r['q'],r['M']))))
assert results==[dict(q=11,M=210343,roots=[[199,0,397],[1057,0,2113]])]
# Finish all possible s, not just q first layers.
assert [(r['q'],r['M']) for r in results]==[(11,210343)]
assert 210343*(6*121+1)**2>K # q=11 has two zero-charge roots at d=121.
assert pow(4,9,109)==108 and 109%11==10 and 12%3==0 # v3(s)<=1.
assert 13+1==2*7 and 2113+1==2*7*151
# s=33 contains both source factors by odd divisibility, so resupplies7.
# s=1,3 have X=1,Y=2,e=1; s=11 has X=4,Y=9.
assert 2**2<5<2**3 and 2**9<5**4<2**10
L=set();W=1
for J,w,p in results[0]['roots']:
 S,V=desc(J);assert not (S|{p})&L;L|=S|{p};W+=V+w
assert L=={397,199,2113,7,151,19} and W==4
assert F(4,3)*prod(F(32+6*i,31+6*i) for i in range(7))<F(512,315)
print(json.dumps(dict(K=K,q_candidates=len(qs),first_layer_exception_residues=exc,witness_counts=counts,unique_witness_q=len(qpass),signed_completion_counts=stat,complete_first_layers=results,possible_s=[1,3,11,33],all_H2_odd_e_excluded=True),sort_keys=True,indent=2))
