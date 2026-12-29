"""Exact upper bounds for the case 3 does not divide n."""
from fractions import Fraction
from collections import Counter
from math import prod
Q=10**14
def ceildiv(x,y):return -(-x//y)
def score(t):return ceildiv(Q*(6*t*t-3*t+2),6*t**3)
goal=69314718055990
if not __debug__:
 raise RuntimeError("Run with assertions enabled")
# Every odd component is 1 mod 6, and the 2-adic exponent is even.
for a in range(2,50,2):
 assert (1+Fraction(1,2**a))*prod(Fraction(6*i+2,6*i+1) for i in range(1,a+2))<2
assert Fraction(goal,Q)+Fraction(1,2**50)<2*sum(Fraction(1,(2*i+1)*3**(2*i+1)) for i in range(20))
R,P,B=3000,139,300000
isp=bytearray([1])*(B+1)
for p in range(2,B+1):
 if isp[p] and p*p<=B:isp[p*p::p]=bytes((B-p*p)//p+1)
pool=[];choices={}
for p in range(5,B+1):
 if not isp[p]:continue
 e=1;t=p
 if p<=P:choices[p]=[]
 while t<=B:
  if t%3==1:
   pool.append((t,p,score(t)))
   if p<=P:choices[p].append((t,e))
  t*=p;e+=1
pool.sort()
nodes=Counter();closed=Counter()
def go(F,table,S,i):
 nodes[i]+=1
 # Upper bound on log of abundance, treating all later choices separately
 value=F
 count=R
 lengths={p:0 for p in S}
 uncharged=set()
 for t,p,c in table:
  if p in uncharged or any((t+1)%q**(b+1)==0 for q,b in S.items()):continue
  for q,b in S.items():
   if (t+1)%q==0:
    lengths[q]+=1
    if lengths[q]>b:break
    value+=c;count-=1;break
  else:value+=c;count-=1;uncharged.add(p)
  if value>=goal or count==0:break
 value+=count*score(B)
 if value<goal:
  closed[i]+=1
  return value
 if i>=len(choices):raise ValueError((i,S,F,value))
 q=list(choices)[i]
 table=[z for z in table if z[1]!=q]
 # If exponent is larger than search range or absent, allow unlimited valuations.
 best=go(F+score(B),table,S,i+1)
 for t,e in choices[q]:
  T=S.copy()
  for p in T:
   x=t+1
   while x%p==0:T[p]-=1;x//=p
  if any(b<0 for b in T.values()):continue
  T[q]=e
  best=max(best,go(F+score(t),table,T,i+1))
 return best
upper=go(0,pool,{},0)
assert upper<goal
print("R, P, B, number of powers, Q, maximum =", R,P,B,len(pool),Q,upper)
print("Visited, closed, max depth =", sum(nodes.values()),sum(closed.values()),max(nodes))
print("Visits by depth",sorted(nodes.items()))
print("Leaves by depth",sorted(closed.items()))
# Minimal component for each eligible prime, with distinct bases.
minimal={}
for t,p,c in pool:minimal.setdefault(p,t)
smallest=sorted(minimal.values())[:R+1]
assert len(smallest)==R+1 and smallest[-1]<B
lower=2**R*prod(smallest)
digits=lower.bit_length()*30103//100000
while lower<10**digits:digits-=1
while lower>=10**(digits+1):digits+=1
assert 10**digits < lower < 10**(digits+1)
print("PASS. If 3 does not divide n then r >=",R+1,", a >=",R,", n > 10^",digits)

