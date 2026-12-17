from collections import defaultdict
from math import gcd
B=defaultdict(list)
for a in range(13,25):
 for b in range(a,35):
  L=a+b-2
  for c in range(2*L-5,(a-1)*(b-1)):
   R=(a*b*c+L+c-1)//(L+c)
   E=a*b-R
   assert E==a*b*L//(L+c)
   if E>3*b: B[a,b,E].append(c)
tails=whole=0
for (a,b,E),cs in B.items():
 L=a+b-2; R=a*b-E
 lo=max(2*L-5,(R-1)*L//(E+1)+1)
 hi=min((a-1)*(b-1)-1,R*L//E)
 assert cs==list(range(lo,hi+1))
 s=E//L
 if E==s*L or (s+1)*(L-s)<=E: continue
 if R%a==0 or (a%2==0 and R%(a//2)==0): continue
 n=0
 for c in reversed(cs):
  if c//gcd(c,R)>4: break
  n+=1
 tails+=n;whole+=n==len(cs)
assert (len(B),sum(map(len,B.values())),tails,whole)==(15783,25726,213,117)
print('constant-r intervals, triples, stripped tail triples, tail-only intervals',len(B),sum(map(len,B.values())),tails,whole)
