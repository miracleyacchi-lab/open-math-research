from fractions import Fraction as F
from math import prod,gcd
from collections import defaultdict,Counter
from itertools import combinations
import json
cases=[[(2,1),(3,1)],[(2,2),(3,1),(5,1)],[(2,1),(3,2),(5,1)],[(2,6),(3,1),(5,1),(7,1),(13,1)],[(2,18),(3,1),(5,4),*[(p,1) for p in [7,11,13,19,37,79,109,157,313]]]]
c=Counter()
def v2(n):return (n&-n).bit_length()-1
for data in cases:
 t=[p**e for p,e in data];m=len(t);N=prod(t);P=prod(z+1 for z in t);assert P==2*N
 allm=(1<<m)-1;f={};h={}
 for s in range(allm+1):
  ns=prod(t[j] for j in range(m) if s>>j&1);ps=prod(t[j]+1 for j in range(m) if s>>j&1);d=2 if s&1 else 1
  I=gcd(P//ps,d*ns);O=gcd(ps,(2//d)*(N//ns));q=F(ps,ns);assert gcd(I,O)==1 and q==F(d*O,I)
  assert q.denominator==I//gcd(I,d)
  side=(allm^s) if s&1 else s;H=sum(v2(t[j]+1) for j in range(m) if side>>j&1)
  assert q.denominator*2>=2**H
  if not s&1:assert q.denominator*2>2**H
  elif side:assert v2(q.denominator)==H-1
  if s and s!=allm:assert 1<q<2
  f[s]=q;h[s]=H;c['cuts']+=1
 for s in range(allm):
  for j in range(m):
   if s>>j&1:continue
   u=f[s];v=f[s|1<<j];z=t[j]
   assert v==u*F(z+1,z);assert u.numerator*v.denominator%z==0
   assert 2*u.denominator*v.denominator>z;c['adjacent']+=1
 for j0 in range(m):
  for order in [list(range(j0,m))+list(range(j0)),list(reversed(list(range(j0,m))+list(range(j0))))]:
   pref=0;bs=[1];hvals=[]
   for j in order:pref|=1<<j;bs.append(f[pref].denominator);hvals.append(h[pref])
   k=order.index(0)+1;assert 2*bs[k-1]*bs[k]>2**data[0][1]
   for K in [1,2,3,5,16,256]:
    assert sum(b<=K for b in bs[1:-1])<=2*K.bit_length()
   burden=sum(v2(t[j]+1)*abs(i+1-k) for i,j in enumerate(order) if j)
   assert prod(bs)*2**(m-1)>=2**burden;c['orders']+=1
 # all nonempty odd subsets, size condition, plus actual full odd-source blocks
 for s in range(2,allm+1,2):
  assert 2**s.bit_count() <= 2**h[s] < 2*f[s].denominator;c['odd_blocks']+=1
 c['UPN']+=1
# synthetic necessary-condition profiles, distinct odd prime labels per case, choose by small slack.
primes=[p for p in range(5,2001,2) if all(p%d for d in range(2,int(p**.5)+1))]
for D in [1,2,3,4]:
 for A in [1,2,4,6]:
  theta=[F(2*i+1,2*i+3) for i in range(A)]
  for mode in range(4):
   allrows=[]
   for i,r in enumerate(primes):
    x=1+(i+mode)%D;th=theta[(3*i+mode)%A];y=1
    while F(2**y)*th<=r**x:y+=1
    f=F(2**y)*th/r**x;assert 1<f<2
    Q=1<<(r.bit_length()-1);allrows.append((f-1,Q,x,th,y,r))
   slack=F(0);bins=defaultdict(int)
   for g,Q,x,th,y,r in sorted(allrows):
    if slack+g>=1:continue
    slack+=g;bins[(Q,x,th,y)]+=1;c['selected']+=1
   cost=sum(F(x*m*(m-1),2*Q) for (Q,x,th,y),m in bins.items());assert cost<=slack<1
   Ns=Counter();Gs=Counter()
   for (Q,x,th,y),m in bins.items():Ns[Q]+=m;Gs[Q]+=1
   c1=sum(F((Ns[Q]-Gs[Q])**2,6*Q*A*D) for Q in Ns)
   c2=sum(F(max(0,Ns[Q]-3*A*D**2)**2,6*Q*A*D) for Q in Ns)
   assert c2<=c1<=cost<1;c['shell_profiles']+=1
b=100;tail=F(6*(b+3),2**b);square=F(12*((b+3)**2+2),2**b);margin=F(1,2**41)-tail;assert margin>0 and square<margin**2
c['threshold']=1
print(json.dumps(dict(sorted(c.items())),sort_keys=True))
