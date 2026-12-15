"""Exact critical budgets and split-slot tests; not full tangent ranks."""
from fractions import Fraction as F
def ceil(x): return -(-x.numerator//x.denominator)
def data(a,b,k,eta):
 L=a+b-2; E=L+k*(b-1)-eta; r=a*b-E
 low=max(b+1,a*b*L//(E+1)-L+1)
 high=min((a-1)*(b-1)-1,a*b*L//E-L)
 return L,E,r,low,high

def allocate(a,b,k,eta,c,kind):
 L,E,r,mi,ma=data(a,b,k,eta)
 assert mi<=c<=ma and (a*b*c+L+c-1)//(L+c)==r
 q=k+eta; G=a-k-3; A=k*(a-1)+eta; S=r*L-c*E
 et=(k+1)*c-r; p=(A-1)//(k+1)
 J=2*a if kind=="general" else a+1
 assert q<=G and 0<=et and (k+1)*et<A*(a-k-1)
 t=(et+p-1)//p
 es=[k]*t+[0]*(J-t)
 rem=et-k*t
 assert rem>=0
 for i in range(t):
  j=min(rem,p-k);es[i]+=j;rem-=j
 assert rem==0 and sum(es)==et and len(es)==J
 if kind=="split":
  h=r-c
  lows=[ceil(F((b-1)*e,A)) for e in es]
  highs=[(b-1-e)//2 for e in es]
  assert A*h-(b-1)*et==S-eta*et
  assert sum(lows)<=h<=sum(highs) and all(l<=u for l,u in zip(lows,highs))
  hh=lows.copy();rem=h-sum(hh)
  for i in range(J):
   j=min(rem,highs[i]-hh[i]);hh[i]+=j;rem-=j
  assert rem==0
  return [(2*hi+e,hi+e,hi,e) for hi,e in zip(hh,es)]
 off=5*a+2 if kind=="general" else None
 lows=[ceil(F((k+1)*b*e,A)+(off if off is not None else 3*e+2)) for e in es]
 lows=[z+(-e-z)%(k+1) for z,e in zip(lows,es)]
 highs=[b-1-(b-1+e)%(k+1) for e in es]
 assert sum(lows)<=r<=sum(highs) and all(l<=u for l,u in zip(lows,highs))
 rem=r-sum(lows);ns=lows.copy()
 for i in range(J):
  add=min(rem,highs[i]-ns[i]);ns[i]+=add;rem-=add
 assert rem==0
 for n,e in zip(ns,es):
  u=(n+e)//(k+1);h=n-u
  assert n<b and n==(k+1)*u-e and e<u<n
  if e:
   cap=n-e-k+(q-1)*(n-k)+(G-q)*h
   assert b*e-n*k<=cap-G*(e-1)
 return ns

wd=bi=sp=0
for a in range(5,41):
 for k in range(1,(a-3)//2+1):
  for eta in {0,a-2*k-3}:
   for b in (100*a**4,100*a**4+1):
    L,E,r,lo,hi=data(a,b,k,eta)
    if lo>hi:continue
    for c in (lo,(lo+hi)//2,hi):
     allocate(a,b,k,eta,c,"general")
     wd+=1
 for b in (10*a**3,10*a**3+1,a**3,a**3+1):
  for eta in ({0,a-5} if b>=10*a**3 else {0}):
   L,E,r,lo,hi=data(a,b,1,eta)
   for c in (lo,(lo+hi)//2,hi):
    allocate(a,b,1,eta,c,"strip")
    bi+=1
 for b in (a*a,a*a+a-1):
  L,E,r,lo,hi=data(a,b,1,0)
  for c in range(lo,hi+1):
   allocate(a,b,1,0,c,"split")
   sp+=1
print("all-k arithmetic",wd,"wide-strip arithmetic",bi,"quadratic all-c arithmetic",sp)

# Structural support check on normalized Fourier coefficient payloads.
# For each item use independent tags (column,t) for t>=owned.
# An owned bottom coefficient occupies the union of its independent tags;
# this overapproximation makes the triangularity check robust to values.
def support_test(a,b,eta,n,u,h,e):
 if not e:return (0,0)
 G=a-4;q=eta+1
 sizes=[e-1 if j<n else e for j in range(b)]
 loops=[(j,sz) for j,sz in enumerate(sizes) if sz>0]
 if not loops: return (0,0)
 j0=n
 loops.remove((j0,e))
 groups=[[] for _ in range(G)]
 groups[0]=[(j0,1 if j0<n else 0,e,e)]
 # Segment data: column, first coefficient index, first Fourier slot, length.
 at=0
 for l in range(1,q):
  pos=1
  while at<len(loops) and pos+loops[at][1]<=n:
   j,sz=loops[at];groups[l].append((j,int(j<n),pos,sz))
   pos+=sz;at+=1
 r=0;pos=2*e
 for j,tot in loops[at:]:
  left=tot;lo=int(j<n)
  while left:
   if pos==n:
    r=q if r==0 else r+1
    assert r<G
    pos=u
   ln=min(left,n-pos)
   groups[r].append((j,lo,pos,ln))
   pos+=ln;lo+=ln;left-=ln
 tested={};extra={};split=0
 for l,segments in enumerate(groups):
  for j,lo,pos,ln in segments:
   for offset in range(ln):
    key=(l,pos+offset)
    assert key not in tested
    tested[key]=(j,lo+offset)
   if ln!=sizes[j]:split+=1
   for t in range(e):
    deg=(pos+t-lo)%n
    tags={(j,t)} if t or j>=n else {(j,c) for c in range(1,e)}
    extra.setdefault((l,deg),set()).update(tags)
 known=set()
 def solve(rows):
  for l in rows:
   for pos in sorted([z for i,z in tested if i==l],reverse=True):
    key=(l,pos);v=tested[key];s=extra[key]-known
    assert s=={v},(a,b,eta,n,u,e,key,s)
    known.add(v)
 solve(reversed(range(q,G)))
 assert all(extra.get((0,x),set())<=known for x in range(e))
 solve([0])
 solve(range(1,q))
 assert len(known)==b*e-n
 return 1,split
total=split=0
for a in range(5,21):
 for eta in range(a-4):
  A=a+eta-1;p=(A-1)//2
  for b in (max(a*a,A*(p+3)),max(a*a,A*(p+3))+1,max(a*a,A*(p+3))+A):
   for e in range(1,p+1):
    h=ceil(F((b-1)*e,A))
    for h0 in (h,h+1):
     n=2*h0+e
     if n>=b:continue
     b0,sp=support_test(a,b,eta,n,h0+e,h0,e)
     total+=b0;split+=sp
assert split>0
print("normalized support checks",total,"split segments",split)
print("PASS: exact arithmetic and coefficient-support order only")

