"""Independent BFS: scan each odd integer and factor its smooth quotient.
Checks all exact gap certificates and the resulting cap using integer comparisons.
"""
import json
from collections import deque
from fractions import Fraction as F
from math import isqrt,lcm
from functools import lru_cache

def prime(p):
 return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

@lru_cache(None)
def check(wmax,ts):
 T=F(ts);assert T.denominator%2==0 and T>1
 pending=deque([(1,0,F(1))]);nodes=edges=maxbound=0;gap=None
 while pending:
  p,w,f=pending.popleft();nodes+=1
  assert T!=f
  d=abs(T-f)/2;gap=d if gap is None else min(gap,d)
  if f>T:continue
  B=int(1+4*f/(T-f));maxbound=max(B,maxbound)
  for q in range(p+2,B+1,2):
   if (q+1)%p:continue
   z=(q+1)//p;h=t=0
   while z%2==0:z//=2;h+=1
   while z%5==0:z//=5;t+=1
   if z==1 and h>=1 and t+w<=wmax and q!=5 and prime(q):
    pending.append((q,w+t,f*F(q+1,q)));edges+=1
 return gap,nodes,edges,maxbound

def cap(c,d):
 # 2^n*d<=c iff 2^n <= floor(c/d)
 return max(0,int(F(c,1)/d).bit_length()-1)

x=json.load(open('packet_path_cap.json'));checks=0
for case in x['cases']:
 W0=case['W0'];norms={};packets={}
 for r in case['rows']:
  v=check(r['W'],r['T']);assert v==(F(r['delta']),r['nodes'],r['edges'],r['maxbound']);checks+=1
  if r['kind']=='normalized':norms[r['W']]=(F(r['T']),v[0])
  else:
   key=(r['M'],r['W'],F(r['U']));assert key not in packets
   assert F(r['T'])==key[2]*(1+F(1,2**key[0]))
   assert cap(3,v[0])==r['Mq_cap'];packets[key]=r['Mq_cap']
 assert set(norms)==set(range(1,W0+1))
 for w,(T,d) in norms.items():
  assert 1<T<2 and T.numerator==5**w
 B=max([7]+[cap(2,d) for T,d in norms.values()]);bcap=max(2**j for j in range(B.bit_length()) if 2**j<=B)
 Mmax=max([bcap]+[cap(1,1-T/2) for T,d in norms.values()]+[cap(2,d) for T,d in norms.values()])
 expected=set()
 for M in range(1,Mmax+1):
  for W in range(W0+1):
   # U>1/2 and U<2 guarantees z in [0,3W+1].
   for z in range(3*W+2):
    U=F(5**W,2**z)
    if F(2**M,2**M+1)<U<2:expected.add((M,W,U))
 assert expected==set(packets)
 Nmax=max([1]+list(packets.values()))
 assert (bcap,Mmax,Nmax)==(case['bcap'],case['Mmax'],case['Nmax'])
 assert str(bcap*lcm(*range(1,Nmax+1)))==case['a_cap']
# Original H2 filters, for W0<=3: b<=8, b=4 and 8 excluded.
assert x['cases'][3]['bcap']==8 and x['cases'][3]['Nmax']==16
# 5^21>=2^48 (existing transfer lower bound X>=21).
assert 5**21>=2**48
from itertools import product
cand=[]
for b in (1,2):
 # maximal prime powers q^j <=16/b. Enumerate every possible u.
 pp=[]
 for q in range(3,16//b+1,2):
  if prime(q):
   powers=[1];v=q
   while b*v<=16:powers.append(v);v*=q
   pp.append(powers)
 for f in product(*pp):
  from math import prod
  a=b*prod(f)
  if a>=48 and a%6 not in (3,5) and a%10!=5 and a%14!=7:cand.append(a)
assert sorted(cand)==[70,210]
assert 2**14+1==5*29*113 and prime(29) and prime(113)
for a in cand:
 assert a%14==0 and a//14%2==1 and pow(2,a,29)==28 and pow(2,a,113)==112
assert (29+1)%3==(113+1)%3==0
print(json.dumps({'status':'INDEPENDENT_PACKET_PATH_CAPS_VERIFIED','rows':checks,'unique_W_target_pairs':check.cache_info().currsize,'unique_nodes':sum(r['nodes'] for r in x['cases'][-1]['rows']),'unique_edges':sum(r['edges'] for r in x['cases'][-1]['rows']),'max_examined_label_bound':max(r['maxbound'] for r in x['cases'][-1]['rows']),'residual_original_H2_a':sorted(cand),'residual_after_duplicate_3':[]},indent=2,sort_keys=True))
