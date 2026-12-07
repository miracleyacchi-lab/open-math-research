"""Two-denomination exact demand test (sufficient for full tangent span)."""
from dynamic import parameters,core_rank,cd,divisor,bound

def up(x,p):return x+(p-x)%2
def down(x,p):return x-(x-p)%2

def coin_plan(D,k,L,q2,q3):
 # Solve 2 x_i + 3 y_i = D_i, 0<=x_i<=q2 L, 0<=y_i<=q3 L,
 # sum x_i<=q2 k, sum y_i<=q3 k. Intervals in y_i have step 2.
 low=[];high=[]
 for v in D:
  l=up(max(0,cd(v-2*q2*L,3)),v%2)
  h=down(min(q3*L,v//3),v%2)
  if l>h:return None
  low.append(l);high.append(h)
 a=sum(low);b=sum(high);p=a%2
 y=up(max(a,cd(sum(D)-2*q2*k,3)),p)
 if y>min(b,q3*k):return None
 Y=low[:];rem=y-a
 for i in range(len(Y)):
  add=min(rem,high[i]-Y[i]);Y[i]+=add;rem-=add
 assert rem==0
 X=[(v-3*y)//2 for v,y in zip(D,Y)]
 assert all(0<=x<=q2*L and 0<=y<=q3*L and 2*x+3*y==v for x,y,v in zip(X,Y,D))
 assert sum(X)<=q2*k and sum(Y)<=q3*k
 return X,Y

def test(d,m,Z):
 s,r,h,k,W,e,A=parameters(d,m);L=min(k,(d-2*e)//2)
 if not(1<=h<=d and 1<=k<=h and L>=1 and sum(Z)<=k):return None
 # W even: no filler. W odd: reserve width three, or five if needed.
 rems=[0,2,4] if W%2==0 else [3,5]
 for rem in rems:
  if W-rem<4:continue
  U=h*h-k-e*rem
  # total corank after head gains is [2A - 4 * sum B tokens - core_rank]_+.
  # in units D= (head gain per scalar)/2, require 4D>=2A-M.
  D=[cd(max(0,2*A-core_rank(h,U,z)),4) for z in Z]
  D=[2 if x==1 else x for x in D]
  if 2*sum(D)>k*(W-rem):continue
  for q3 in range((W-rem)//6+1):
   left=W-rem-6*q3
   if left%4:continue
   q2=left//4
   z=coin_plan(D,k,L,q2,q3)
   if z is not None:return rem,q2,q3,D,*z
 return None

def choose(d,m):
 s,r,h,k,W,e,A=parameters(d,m)
 if not(1<=k<=h<=d):return None
 # same uniform group options as in dynamic bound
 for z in range(1,k+1):
  n,b=divmod(k,z);Z=[z]*n+([b] if b else [])+[0]*(s-n-(b>0))
  p=test(d,m,Z)
  if p is not None:return Z,p
 return None

if __name__=='__main__':
 import itertools,random
 rng=random.Random(21990)
 for _ in range(1500):
  s=rng.randint(1,4);k=rng.randint(1,5);L=rng.randint(1,k);q2=rng.randint(0,2);q3=rng.randint(0,2);D=[rng.randint(0,20) for _ in range(s)]
  poss=[[(x,y) for x in range(q2*L+1) for y in range(q3*L+1) if 2*x+3*y==v] for v in D]
  ok=any(sum(x for x,y in q)<=q2*k and sum(y for x,y in q)<=q3*k for q in itertools.product(*poss))
  assert (coin_plan(D,k,L,q2,q3) is not None)==ok
 print('EXHAUSTIVE_SMALL_COIN_PASS',1500,flush=True)
 # Exact perfect-only comparison, including all divisible widths below quadratic threshold.
 counts={'perfect':0,'eligible':0,'prior_dynamic':0,'mixed':0,'extra':0};extra=[]
 for d in range(4,81):
  s=d+1
  for m in range(2*s,2*d*d+d-(4 if d%2==0 else 2)):
   if s*m*m%(m+d):continue
   counts['perfect']+=1
   if not(1<=parameters(d,m)[3]<=parameters(d,m)[2]):continue
   counts['eligible']+=1
   old=any(z[0]<divisor(d,m) for B in (2,3,4) if (z:=bound(d,m,B)) is not None)
   counts['prior_dynamic']+=old
   q=choose(d,m)
   counts['mixed']+=q is not None
   if not old and q is not None:
    counts['extra']+=1
    if len(extra)<20:extra.append((2*s,m,q[1][:3]))
 print('PERFECT_MIXED',counts,flush=True)
 print('EXTRA_EXAMPLES',extra,flush=True)
