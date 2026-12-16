import collections
def entries():
 for a in range(13,14):
  for b in range(35,65):
   l=a+b-2
   for E in range(3*b+1,a*b*l//(3*l-5)+1):
    r=a*b-E
    c=min((a-1)*(b-1)-1,r*l//E)
    k=max(2*l-5,(r-1)*l//(E+1)+1)
    if k<=c:yield (a,b,c),(r,E,c-k+1,r*l-c*E)
def easy(a,b,c,r):
 if b*c<=r+r//a*(b+c-2) or a*c<=r+r//b*(a+c-2):return 1
 if a*b<=r+min(r//c,a//2)*(a+b-2):return 2
 if c%2==0 and 2*a*b<=2*r+min(2*r//c,a)*(a+b-2):return 3
 return 0
from collections import Counter
Q,T=Counter(),Counter()
for (a,b,c),(r,E,w,s) in entries():
 t=easy(a,b,c,r);Q[t]+=1;T[t]+=w
print('intervals',sum(Q.values()),dict(Q))
print('triples',sum(T.values()),dict(T))
assert sum(Q.values())==2071 and Q[0]==1813 and sum(T.values())==2530 and T[0]==2204
