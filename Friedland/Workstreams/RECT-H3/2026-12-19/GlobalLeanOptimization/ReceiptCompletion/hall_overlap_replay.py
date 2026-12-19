import sys
from itertools import accumulate
from collections import Counter
import hashlib
from pathlib import Path
sys.path.insert(0,sys.argv[1])
from hall_window import graph, hall_window
exec(Path(__file__).with_name('actual.py').read_text().split('C=Counter()')[0])
C=Counter(); H=hashlib.sha256()
for a in range(25,48):
 for b in range(a,4*a):
  L=a+b-2
  for t in range(5,L-5):
   if t*(t+a+3)>2*(a-7)*L:break
   c=L+t; E=a*b*L//(2*L+t);r=a*b-E
   j=1
   while j+1<a and (j+1)*(L-j)<=E:j+=1
   if E<=j*L or not(r%a and r%b) or ok(a,b,c,r) or ok(b,a,c,r):continue
   h,k=hall_window(a,b,t)
   M,K,d,e,X=graph(a,b,t)
   S=[m*w for m,w in zip(M,d)]; Q=sum(S); slack=Q-sum(max(x,0) for x in X)
   Z=[max(x,0)+(i+1)*slack//a-i*slack//a for i,x in enumerate(X)]
   D=[Z[(i+k)%a] for i in range(a)]
   assert sum(D)==Q
   P=list(accumulate(S,initial=0)); T=list(accumulate(D,initial=0))
   def lift(U,i):
    q,r=divmod(i,a)
    return U[r]+q*Q
   shift=max(lift(P,i-h+1)-T[i] for i in range(a))
   assert shift<=min(P[i+1]-T[i+1] for i in range(a))
   used=[0]*a
   for i in range(a):
    row=[]
    for j in range(i-h+1,i+1):
     v=max(0,min(lift(P,j+1),T[i+1]+shift)-max(lift(P,j),T[i]+shift))
     used[j%a]+=v;row.append(v)
    assert sum(row)==D[i]
    H.update(f'{a},{b},{c},{h},{k},{i},{row}\n'.encode())
   assert used==S
   C[h]+=1
print(C,H.hexdigest())
