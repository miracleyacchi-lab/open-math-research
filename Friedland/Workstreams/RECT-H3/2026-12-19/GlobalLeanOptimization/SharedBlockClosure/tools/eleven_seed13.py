from itertools import combinations
from random import Random
P=1009; nodes=range(13)
def coeff(ss):
 out=[1]
 for i in ss:
  out=[(-i*out[0])%P]+[(out[j-1]-i*out[j])%P for j in range(1,len(out))]+[1]
 return out
def reduce(basis,v):
 v=v[:]
 for k,u in basis:
  x=v[k]
  v=[(a-x*b)%P for a,b in zip(v,u)]
 return v
def insert(basis,v):
 v=reduce(basis,v)
 if not any(v):return False
 k=next(i for i,x in enumerate(v) if x)
 basis.append((k,[x*pow(v[k],-1,P)%P for x in v]))
 return True
ss=list(combinations(nodes,8))
A=[coeff(i) for i in ss]; C=[coeff(sorted(set(nodes)-set(i))) for i in ss]
rng=Random(187)
for m in range(200):
 I=sorted(rng.sample(range(len(ss)),6))
 Ba=[];Bc=[]
 if not all(insert(Ba,A[i]) and insert(Bc,C[i]) for i in I):continue
 if any(not any(reduce(Ba,a)) for i,a in enumerate(A) if i not in I):continue
 extras=[]
 # linear functional vanishing on all 6 but not on all other partition points
 for x,y,z in combinations(range(9),3):
  pass
 B=[]
 for i in I: insert(B,[a*b%P for a in A[i] for b in C[i]])
 for i in range(len(ss)):
  if i not in I and insert(B,[a*b%P for a in A[i] for b in C[i]]):extras.append(i)
 print('seed', [ss[i] for i in I], 'dimker=',len(B),'extras', extras); break
else: print('none')
from math import lcm
from sympy import Matrix
def coeffZ(ss):
 out=[1]
 for i in ss:
  out=[-i*out[0]]+[out[j-1]-i*out[j] for j in range(1,len(out))]+[1]
 return out
Az=[coeffZ(i) for i in ss]
ker=Matrix([Az[i] for i in I]).nullspace()
for n in range(1,1290):
 v=sum((n**j * z for j,z in enumerate(ker)),Matrix.zeros(9,1))
 if all(sum(aa*bb for aa,bb in zip(v,Az[i])) for i in extras):
  L=lcm(*(x.q for x in v)); vv=[int(L*x) for x in v]
  assert all(sum(aa*bb for aa,bb in zip(vv,Az[i]))==0 for i in I)
  print('ell=',vv,'m=',n,'extra min=',min(abs(sum(aa*bb for aa,bb in zip(vv,Az[i]))) for i in extras))
  # Lift all three restricted lists to the common first-factor model
  # H ⊕ F^3 inside F^9 ⊕ F^3. The H component uses nine entries,
  # so this avoids choosing any rational basis of H.
  vv=[x%P for x in vv]
  J=[]; LL=[]
  j0=next(i for i,x in enumerate(vv) if x)
  def common(j,i):
   aa=A[i][:]+[0,0,0]
   mu=sum(x*y for x,y in zip(vv,aa))%P
   aa[j0]=(aa[j0]-mu*pow(vv[j0],-1,P))%P
   if j is None:
    assert mu==0
   else:
    aa[9+j]=mu
   return [a*b%P for a in aa for b in C[i]]
  bb=[]
  for i in I: assert insert(bb, common(None,i))
  U=[[],[],[]]
  for j in range(3):
   for i in extras:
    if insert(bb,common(j,i)): U[j].append(i)
    if len(U[j])==6:break
   assert len(U[j])==6
  for j,ncap in enumerate([16,16,15]):
   for i in extras:
    if insert(bb,common(j,i)): U[j].append(i)
    if len(U[j])==ncap:break
   assert len(U[j])==ncap
  assert len(bb)==53
  print('full rank=',len(bb), 'spare lists=',U)
  break
