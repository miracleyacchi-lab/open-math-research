from random import Random
from collections import Counter
def standard(A,B,C):
 L=A+B-2;R=(A*B*C+L+C-1)//(L+C);m,q=divmod(R,A)
 return L,R,m,q
def gap(A,B,C):
 L,R,m,q=standard(A,B,C);k=B-m
 if m<1 or m+bool(q)>=B:return
 n=A-q
 D0=(k-1)*(C-m)-(R-C);D1=(k-2)*(C-m-1)-(R-C)
 a=max(0,D0);b=max(0,D1)
 # For target counts u low,v high: capped weighted supply across all sources.
 for u in range(n+1):
  for v in range(q+1):
   cc=u*(k-1)+v*(k-2)
   supply=m*(u*min(m-1,max(0,cc-(k-1)))+(n-u)*min(m-1,cc))+(m+1)*(v*min(m,max(0,cc-(k-2)))+(q-v)*min(m,cc))
   delta=u*a+v*b-supply
   if delta>0:return (delta,u,v,A,B,C,R,m,q,k,D0,D1,R*L-(A*B-R)*C)
 return False
if __name__=='__main__':
 c=Counter();examples=[];rng=Random(532)
 for i in range(25000):
  A=rng.randrange(4,60);B=rng.randrange(A,100);C=rng.randrange(A+B-1,(A-1)*(B-1));x=gap(A,B,C)
  if x is None:continue
  c['tested']+=1
  if x:c['fail']+=1;examples.append(x)
 print(c,flush=True);print(examples[:30],flush=True)
