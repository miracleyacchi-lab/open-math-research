"""Independent integer/rational calculations; no SymPy."""
from fractions import Fraction as F
from math import prod
P=[3,5,7,11,13,17]
def factors(x):
 out={}; p=2
 while p*p<=x:
  while x%p==0: out[p]=out.get(p,0)+1; x//=p
  p+=1
 if x>1: out[x]=1
 return out
counts=dict(moment=0,decomposition=0,cofactor=0,crt=0,path=0)
for mask in range(64):
 H=[q for i,q in enumerate(P) if mask>>i&1]
 coeff=[F(1)]
 for q in H:
  c=coeff[:]+[F(0)]
  for i,v in enumerate(coeff): c[i+1]+=v/F(q-2)
  coeff=c
 z=sum(coeff); s1=sum(i*v for i,v in enumerate(coeff)); s2=sum(i*i*v for i,v in enumerate(coeff))
 mu=sum((F(1,q-1) for q in H),F(0)); assert z==prod(F(q-1,q-2) for q in H)
 assert s1==z*mu and s2==z*(mu*mu+sum((F(q-2,(q-1)**2) for q in H),F(0)))
 C=sum((F(1,q) for q in H),F(0)); assert z+2*s1+s2<=4*z*(1+C)**2
 counts['moment']+=1
for m in range(4,5001,2):
 v=m; power2=1
 while v%2==0: v//=2; power2*=2
 s=d=1; ds=[]
 for q,j in factors(v).items():
  if j==1: d*=q; ds.append(q)
  else: s*=q**j
 assert m==power2*s*d and not set(factors(s))&set(factors(d)); counts['decomposition']+=1
 X=m//2
 if power2**4<=X and s**4<=X:
  assert d*d>X and ds
  r=ds[-1]; A=m//r
  assert r**(2*len(ds))>X and len(ds)<=len([q for q in factors(A) if q!=2])+1 and A%2==0
  counts['cofactor']+=1
for A in range(2,42,2):
 for d in (2,3,5,6,10,15,21,30,35,42,70,105):
  allowed=[t for t in range(1,d+1) if all((t%q==0 or (A*t-1)%q==0) for q in factors(d))]
  rho=prod(len({t for t in range(q) if t%q==0 or (A*t-1)%q==0}) for q in factors(d))
  assert len(allowed)==rho
  for Y in (3,17,61):
   cnt=sum(max(0,(Y-t)//d+1) for t in allowed); assert abs(d*cnt-Y*rho)<=d*rho
   counts['crt']+=1
for X in range(3,103):
 for offset in range(1,X+1):
  assert 2*(X+offset)-1>=2*X+1; counts['path']+=1
print(counts)
