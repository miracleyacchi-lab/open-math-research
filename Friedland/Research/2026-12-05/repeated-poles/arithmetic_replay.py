"""Integer-only checks; not a substitute for the geometric proof."""
from functools import lru_cache
from itertools import combinations_with_replacement

def cap(D,e,h,s):return min(max(D,e),s*min(h,D,e))
def opt(D,e,s,B,C):
    g=min(B,C);k,l=divmod(max(B,C),g)
    return (g-l)*cap(D,e,k+1,s)+l*cap(D,e,k+2,s)

n=0;strict=0
for D in range(2,10):
 for e in range(2,12):
  for s in range(1,min(D,e)+1):
   @lru_cache(None)
   def dp(B,C):
    if B==0 or C==0:return 0 if B==C==0 else -100000
    return max(cap(D,e,i+j,s)+dp(B-i,C-j) for i in range(1,B+1) for j in range(1,C+1))
   for B in range(1,9):
    for C in range(1,9):
     g=min(B,C);k,l=divmod(max(B,C),g);old=(g-l)*min(s*(k+1),D,e)+l*min(s*(k+2),D,e)
     assert opt(D,e,s,B,C)==dp(B,C)>=old
     strict+=opt(D,e,s,B,C)>old;n+=1
print('mixed capacity DP',n,'strict improvements',strict)
# Verify balanced prefixes for every descending profile of length <=7 with increments <=7.
n=0
for D in range(1,8):
 for seq in combinations_with_replacement(range(8),D):
  seq=seq[::-1];total=sum(seq);q,r=divmod(total,D)
  assert all(sum(seq[:k])>=k*q+min(k,r) for k in range(D+1));n+=1
print('integer majorization profiles',n)
n=0
for D in range(3,61):
 for E in range(D,D+80):
  for s in range(2,D+1):
   if 2*D%s:continue
   e=s*E;a=D+2;p=D*e-s;q=2*D;h=D;t=D-1
   assert (p%s,q%s)==(0,0)
   assert D*(e-(e-s))+e*(D-D)==h*s==cap(D,e,h,s)
   b=D*(p//s);c=e*(q//s);r=p*q//s
   assert r*(a+b+c-2)==a*b*c and 5<=a<=c<=b<=(a-1)*(c-1)
   n+=1
print('perfect family parameter triples',n)
