from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
import json,time,sys
X=int(sys.argv[1]); B=int(sys.argv[2]); limit=int(sys.argv[3]) if len(sys.argv)>3 else 250000
rows=json.load(open(sys.argv[4] if len(sys.argv)>4 else f'rows_{X}.json')); Y=(5**X).bit_length()-1; H=Y-6
R=F(626*2**H,5**(X+1)); lo=R*F(5**41,5**41+1)
small=tuple(p for p in range(2,1000) if all(p%d for d in range(2,isqrt(p)+1)))
@lru_cache(maxsize=100000)
def possible(n):
 if any(n%p==0 for p in small if n!=p):return False
 d=n-1;s=(d&-d).bit_length()-1;d>>=s
 for a in (2,3,5,7,11):
  if a>=n:continue
  x=pow(a,d,n)
  if x in (1,n-1):continue
  for i in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True
@lru_cache(maxsize=100000)
def root_ok(p):
 if p%8!=1:return False
 n=p-1;n//=n&-n
 if pow(5,4*n,p)!=p-1:return False
 for q in (3,5,7):
  n=p-1
  while n%q==0:n//=q
  if pow(5,n,p)!=1:return False
 return True

def admissible_e(e):
 if e<41 or e%8!=4:return False
 if any(e%(2*d)==d for d in (5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38)):return False
 return not any(e%p==0 for p in (11497,18013,11071))

def subsets(roots,cap):
 out=[(1,())]
 for p in roots:out += [(v*p,s+(p,)) for v,s in out if v*p<=cap]
 return out
nodes=tried=kept=terminal=terminal_checks=0;hits=[];closed=0;t0=time.monotonic(); seen=set();aborted=False
class Abort(Exception):pass

def visit(r,T,roots,last):
 global nodes,tried,kept,terminal,terminal_checks
 nodes+=1
 if nodes>limit or tried>limit*10 or time.monotonic()-t0>22:raise Abort()
 D=prod(roots); E=X+1+T; z=5**E; N=626*2**r*D; delta=N-z
 if delta<=0:return
 # Fprefix = 2^(H-r) 5^T / D, R=626 2^H / 5^(X+1)
 # Fprefix/R = z/N
 if r==0:
  terminal+=1
  if delta==1 and admissible_e(E) and all(root_ok(p) for p in roots):hits.append((E,roots))
  return
 if r==1:
  terminal_checks+=1
  # Last root h=1. All non-admissible frontier roots must be consumed.
  bad=prod(p for p in roots if not root_ok(p)); good=tuple(p for p in roots if root_ok(p))
  # Retain subset K of good roots, product k. Last root equation delta*5^w=626*k+1.
  for k,K in subsets(good,D):
   C=D//k; A=626*k+1
   if A%delta:continue
   v=A//delta;w=0
   while v%5==0:v//=5;w+=1
   if v!=1:continue
   p=2*5**w*C-1
   if p<=last or (w+1)%2==0 or not root_ok(p) or not admissible_e(E+w):continue
   if possible(p):
    assert 626*k*p==5**(E+w)+1
    hits.append((E+w,K+(p,)))
  return
 # finite next-label cap, source bound gives p < (r+1)*N/delta
 cap=((r+1)*N-1)//delta
 # lower target e>=41 -> f/R>=5^41/(5^41+1) necessary at completion
 # e may be >41, use current E as a stronger minimum when possible, without huge powers (E already computed)
 Emin=max(41,E); v=5**Emin
 # lower gap ratio lo/R - f/R
 d=v*N-z*(v+1)
 if d>0: cap=min(cap,(r*N*(v+1))//d)
 if cap<=last:return
 # If even r factors as small as the next permissible prime cannot reach lo, prune.
 if z*(last+2)**r*(v+1)<N*(last+1)**r*v:return
 # h=r impossible (last vertex necessarily h=1); select child subsets with bounded product.
 for C,S in subsets(roots,(cap+1)//2):
  others=tuple(q for q in roots if q not in S)
  for h in range(1,r):
   u=(1<<h)*C
   if u>cap+1:break
   w=0
   while u<=cap+1:
    p=u-1
    if p>last and (h+w)%2==1:
     tried+=1
     if tried>limit*10 or time.monotonic()-t0>22:raise Abort()
     if possible(p):
      kept+=1
      visit(r-h,T+w,others+(p,),p)
    u*=5;w+=1
start=int(sys.argv[5]) if len(sys.argv)>5 else 0;stop=int(sys.argv[6]) if len(sys.argv)>6 else len(rows)
rows=sorted(rows,key=lambda x:x[0])[start:stop]
for r,T,roots,fs in rows:
 try:
  visit(r,T,tuple(sorted(roots)),B)
 except Abort:aborted=True;break
 closed+=1
 if closed%100==0:print('closed',closed,'nodes',nodes,'tried',tried,flush=True)
print(json.dumps(dict(X=X,B=B,start=start,stop=stop,total=len(rows),closed=closed,aborted=aborted,nodes=nodes,tried=tried,kept=kept,terminal=terminal,terminal_checks=terminal_checks,hits=hits),sort_keys=True))
