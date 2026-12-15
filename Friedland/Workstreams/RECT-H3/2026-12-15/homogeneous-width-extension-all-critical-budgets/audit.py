"""Independently reconstruct expected seed coverage from the recorded certificates.
Default checks arithmetic/log coverage. --rank additionally replays all seed ranks."""
from pathlib import Path
import re,ast,sys
from math import gcd
import cover,general,surplus,homogeneous,base
p=Path(__file__).parent
replay='--rank' in sys.argv
def parse(line,pattern):
 m=re.fullmatch(pattern,line)
 if not m:return
 return m.groups()
def logs(name):return (p/name).read_text().splitlines()
def tup(s):return ast.literal_eval(s)
def ints(xs):return tuple(map(int,xs))
def checkrank(kind,fn,args,z):
 if replay:
  r=fn(*args)
  assert r==z,(kind,args,r,z)
# Homogeneous a=5 fixed ratio log.
hom=set()
for l in logs('homogeneous.log'):
 v,u,seed,r,N,ok=l.split();v,u,seed,r,N=map(int,(v,u,seed,r,N))
 assert ok=='PASS' and r==N==(3*v-u)*(2*v+u)
 checkrank('homogeneous',homogeneous.rank,(v,u,seed),(r,N));hom.add((v,u))
expected={(v,u) for v in range(5,19) for u in range(2,(v-1)//2+1) if gcd(v,u)==1}
assert hom==expected
# Preexisting run uses cyclic step two, exact original functions and seeds.
A={}
for l in logs('base_5_12.log')+logs('base_13_18.log'):
 m=parse(l,r'BASE (\d+) (\d+) (\d+) dmin (\d+) Q (\d+) d0 (\d+) M (\([^)]*\)) seed (\d+) ranks (\([^)]*\)) PASS')
 if not m:continue
 v,u,j,d,Q,d0=ints(m[:6]);N=tup(m[6]);seed=int(m[7]);z=tup(m[8])
 assert d0<=d and (d-d0)%5==0 and sum(z)==v*(2*v+u)*d0
 M=tuple(x+(d-d0)//5*(3*v-u) for x in N)
 A[v,u,j,d,Q,M]=(d0,N,seed,z)
 checkrank('base',base.ranktest,(v,u,v*d0-3,N,seed),z)
for v,u in hom:
 for j,d,Q,P in cover.progressions(v,u):
  assert Q>=5
  for M in cover.types(v,u,Q):
   assert (v,u,j,d,Q,M) in A,(v,u,j,d,Q,M)
print('PASS all exact-perfect a=5 ratios',len(hom),'base blocks',len(A))
# General completed log + one pinned repair. Failed test on pre-repair shape not counted.
G={};GH={};GR=set();GA={}
for l in logs('general.log')+logs('general_repair.log'):
 m=parse(l,r'HOM (\d+) (\d+) (\d+) (\d+) (\d+) (\([^)]*\)) PASS')
 if m:
  a,n,v,u,seed=ints(m[:5]);z=tup(m[5]);T=n*v+u;M=(a-n)*v-u;assert z==(T*T,0,M*T)
  if (a,n,v,u) not in GH:checkrank('general hom',general.normalized,(a,n,v,u,a*v,[M]*a,seed,True),z)
  GH[a,n,v,u]=(seed,z);continue
 m=parse(l,r'BASE (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\([^)]*\)) (\d+) (\([^)]*\)) PASS')
 if m:
  a,n,v,u,j,D,Q,d0=ints(m[:8]);N=tup(m[8]);seed=int(m[9]);z=tup(m[10]);M0=(a-n)*v-u
  assert d0<=D and (D-d0)%a==0 and sum(z)==v*(n*v+u)*d0
  M=tuple(x+(D-d0)//a*M0 for x in N)
  assert (a,n,v,u,j,D,Q,M) not in G
  G[a,n,v,u,j,D,Q,M]=(d0,N,seed,z)
  checkrank('general base',general.normalized,(a,n,v,u,v*d0-a+2,N,seed),z);continue
 m=parse(l,r'BASEACTUAL (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\([^)]*\)) (\d+) (\([^)]*\)) PASS')
 if m:
  a,n,v,u,j,D,Q=ints(m[:7]);M=tup(m[7]);seed=int(m[8]);z=tup(m[9])
  GA[a,n,v,u,j,D,Q,M]=(seed,z)
  checkrank('general actual',general.normalized,(a,n,v,u,v*D-a+2,M,seed),z);continue
 m=parse(l,r'RATIO (\d+) (\d+) (\d+) (\d+) all progressions PASS (\d+)')
 if m:GR.add(ints(m[:4]))
assert GH.keys()==GR
for a,n,v,u in GR:
 for j,D,Q,P in general.progressions(a,n,v,u):
  if (a,n,v,u,D,Q)==(7,2,7,2,3,4):
   assert general.params(a,n,v,u,D)==(16,28,4) and u*D==6
   D+=P;_,_,Q=general.params(a,n,v,u,D)
  if Q<a:
   for M in general.types(a,n,v,u,Q,False):assert (a,n,v,u,j,D,Q,M) in GA
   D+=P;_,_,Q=general.params(a,n,v,u,D)
  for M in general.types(a,n,v,u,Q):assert (a,n,v,u,j,D,Q,M) in G,(a,n,v,u,j,D,Q,M)
print('PASS general exact-perfect ratios',len(GR),'base blocks',len(G),'actual blocks',len(GA),'one pinned format')
# Surplus: reconstruct every progression and every finite Q from arithmetic, not log summaries.
S={};SA={};SR={}
for l in logs('surplus.log'):
 m=parse(l,r'BASE (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\([^)]*\)) (\d+) (\([^)]*\)) PASS')
 if m:
  v,u,s,j,Q,b,r=ints(m[:7]);N=tup(m[7]);seed=int(m[8]);z=tup(m[9]);M0=3*v-u
  assert r<=b and (b-r)%(5*v)==0 and sum(z)==v*(5*r-sum(N))
  M=tuple(x+(b-r)//(5*v)*M0 for x in N);S[v,u,s,j,Q,M]=(r,N,seed,z)
  checkrank('surplus base',general.normalized,(5,2,v,u,r,N,seed),z);continue
 m=parse(l,r'ACTUAL (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\([^)]*\)) (\d+) (\([^)]*\)) PASS')
 if m:
  v,u,s,Q,b,c=ints(m[:6]);M=tup(m[6]);seed=int(m[7]);z=tup(m[8]);SA[v,u,s,Q,M]=(seed,z)
  assert surplus.shape(5,2,v,u,s,Q)[:2]==(b,c)
  checkrank('surplus actual',general.normalized,(5,2,v,u,b,M,seed),z);continue
 m=parse(l,r'SURPLUS RATIO (\d+) (\d+) progressions (\d+) base blocks (\d+) unresolved \[\]')
 if m:v,u,count,nb=ints(m);SR[v,u]=(count,nb)
assert set(SR)=={(5,2),(7,2),(7,3),(8,3),(9,2),(9,4)}
for v,u in SR:
 got=0
 for s,j,Q,P,hi in surplus.progressions(5,2,v,u):
  if hi is not None:
   for Q0 in range(Q,hi+1,P):
    for M in cover.types(v,u,Q0,False):assert (v,u,s,Q0,M) in SA
  else:
   if Q<5:
    for M in cover.types(v,u,Q,False):assert (v,u,s,Q,M) in SA
    Q+=P
   for M in cover.types(v,u,Q):assert (v,u,s,j,Q,M) in S,(v,u,s,j,Q,M)
  got+=1
 assert got==SR[v,u][0]
print('PASS full-surplus a=5 ratios',len(SR),'progressions',sum(x[0] for x in SR.values()),'base blocks',len(S),'actual blocks',len(SA))
print('PASS total distinct perfect ratio tuples',len(hom)+len(GR),'arithmetic verification; rank replay',replay)
