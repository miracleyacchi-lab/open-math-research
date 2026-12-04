from fractions import Fraction as F
from itertools import combinations
from math import isqrt,prod
from functools import lru_cache
@lru_cache(None)
def prime(n):
 if n<2:return False
 if n%2==0:return n==2
 return all(n%d for d in range(3,isqrt(n)+1,2))
def rank1(w):return all(a*c==b*b for a,b,c in zip(w,w[1:],w[2:]))
def gap(T,limit=1000000):
 count=0; capmax=0; maxprime=0; min_gap=T-1
 def go(labels, roots, paths, leaves, f):
  nonlocal count,capmax,maxprime,min_gap
  count+=1;min_gap=min(min_gap,(T-f)/2)
  B=(8*T/(T-f)).__floor__()+1 # L=2, 2L=4; desired <=gap/2
  capmax=max(capmax,B);maxprime=max(maxprime,labels[-1] if labels else 0)
  if B>limit:raise RuntimeError(('cap',B,labels))
  low=labels[-1] if labels else 2
  for k in range(len(roots)+1):
   for kids in combinations(roots,k):
    J=prod(kids); u=2*J
    while u<=B+1:
     v=u
     while v<=B+1:
      p=v-1
      if p>low and p!=5:
       f1=f*F(p+1,p)
       if f1<T:
        newpaths=tuple(w+(v//q,) for q in kids for w in paths[q]) if kids else ((),)
        newleaves=leaves if kids else leaves+(p,)
        if rank1(newleaves) and all(rank1(w) for w in newpaths) and prime(p):
         rr=tuple(q for q in roots if q not in kids)+(p,)
         pp={q:paths[q] for q in rr if q!=p};pp[p]=newpaths
         go(labels+(p,),rr,pp,newleaves,f1)
      v*=5
     u*=2
 go((),(),{},(),F(1))
 return count,capmax,maxprime,str(min_gap)

import json
def factor(n):
 out={};d=2
 while d*d<=n:
  while n%d==0:out[d]=out.get(d,0)+1;n//=d
  d=3 if d==2 else d+2
 if n>1:out[n]=out.get(n,0)+1
 return out

def closure(a,e):
 from collections import Counter
 count=Counter();seen=set();queue=[]
 for n in [2**a+1,5**e+1]:
  fac=factor(n);count.update(fac);queue.extend(p for p in fac if p not in (2,5))
 while queue:
  p=queue.pop()
  if p in seen:continue
  seen.add(p);fac=factor(p+1);count.update(fac);queue.extend(q for q in fac if q not in (2,5))
  if count[2]>a+1 or count[5]>e or any(v>1 for q,v in count.items() if q not in (2,5)):return None
 if count[2]!=a+1 or count[5]!=e:return None
 if any(count[p]!=1 for p in seen):return None
 paths={};leaves=[]
 for p in sorted(seen):
  kids=[q for q in factor(p+1) if q not in (2,5)]
  paths[p]=[w+((p+1)//q,) for q in kids for w in paths[q]] if kids else [()]
  if not kids:leaves.append(p)
 if rank1(leaves) and all(rank1(w) for ww in paths.values() for w in ww):return sorted(seen)
 return None

def main():
 targets=sorted(set([F(5,4),F(3,2),F(2)]+[F(2*b**k,b**k+1) for b in (2,5) for k in range(1,7)]))
 rows={str(t):gap(t) for t in targets}
 M=next(m for m in range(2,100) if F(6,2**m)<F(rows['2'][3]))
 assert M==7
 delta=min(F(rows[str(F(2*b**k,b**k+1))][3]) for b in (2,5) for k in range(1,M))
 A=next(m for m in range(M,100) if F(2,2**m)<delta)
 hits=[]
 for a in range(1,A):
  for e in range(1,A):
   p=closure(a,e)
   if p is not None:hits.append([a,e,p,2**a*5**e*prod(p)])
 print(json.dumps(dict(rows=rows,M=M,delta=str(delta),A=A,box=(A-1)**2,hits=hits),indent=2))
if __name__=='__main__':main()
