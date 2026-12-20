from collections import defaultdict,Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
A=defaultdict(list)
for a in range(9,65):
 for b in range(a,65):
  L=a+b-2
  for c in range(L+1,min((a-1)*(b-1),a*L//2+1)):
   r=(a*b*c+L+c-1)//(L+c)
   E=a*b-r
   if 2*b<E<=3*b: A[a,b,E].append(c)
got=set(); counts=Counter(); rank=[]; tails=0; pos=0
for line in Path("third.tsv").read_text().splitlines():
 a,b,E,l,h,x,method,k,par=line.split()
 a,b,E,l,h,x,k,par=map(int,(a,b,E,l,h,x,k,par)); key=a,b,E
 J=A[key]; assert key not in got and J==list(range(l,h+1));got.add(key)
 r=a*b-E; L=a+b-2; f=E-L
 normal=f<=9 or L>=f*f-2*f
 j=max(q for q in range(1,a+1) if q*(L-q+1)<=E)
 positive=E<=j*L
 divisible=(r%(a//gcd(a,2))==0)
 if normal or positive or divisible:
  assert method==('normal' if normal else 'positive' if positive else 'divisible') and x==h and k==par==0
 else:
  remain=[c for c in J if c//gcd(r,c)>4]
  assert x==max(remain,default=0)
  tails+=sum(c>x for c in J)
  if not remain:assert method=='reduced'
  if method.endswith('_integer'):
   K=(E+b-2)//(b-1); D=x-L
   for w in range(1,L):
    for g in range(1,f+1):
     p=w+g; u=L-w
     if (x-w)*g<(r-E-D)*w+1:continue
     if u<=b+1-K and D*p<(r-E-u)*w+1:continue
     loss=0 if u<=b-k else min(g,max(0,E-2*(L-1)))
     assert k*u*g-k*(k-1)*loss+max(0,1+r*w-x*p)>p*(E-p),(key,x,k,w,g)
  if method=='rank':rank.append(f'{a} {b} {x}\n')
 counts[method]+=1
assert got==set(A)
assert len(rank)==2282 and tails==719 and counts['higher_integer']+counts['marked_integer']==173
assert sha256(''.join(rank).encode()).hexdigest()=="75c617695401b8aca1f1ea0a4fa96986c108a2a26bc75660b8520f5db828fee6"
print('direct geometry-box enumeration, intervals, triples',len(A),sum(map(len,A.values())))
print('exact precedence and reduced tails',tails)
print('direct w,g exclusion at',counts['higher_integer']+counts['marked_integer'],'selected endpoints')
print('rank list',len(rank),sha256(''.join(rank).encode()).hexdigest())
