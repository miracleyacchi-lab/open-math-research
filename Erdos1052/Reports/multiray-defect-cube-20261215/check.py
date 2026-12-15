from itertools import product
from random import Random
from math import prod
r=Random(1052)
counts=[0,0,0,0]
for k in range(2,8):
 for _ in range(100):
  p=[r.randrange(3,100,2) for i in range(k)]
  m=[[2**r.randrange(1,5)*5**r.randrange(3) for j in range(2)] for i in range(k)]
  P=[[p[i],m[i][0]*p[i]-1] for i in range(k)]
  for i in range(k): P[i].append(m[i][1]*P[i][1]-1)
  M=[[1,m[i][0],prod(m[i])] for i in range(k)]
  D,A=r.randrange(1,30),r.randrange(1,20)
  def R(v): return D*prod(P[i][v[i]] for i in range(k))-A*prod(M[i][v[i]] for i in range(k))
  for a,b in product(range(2),repeat=2):
   base=(a,b)+(0,)*(k-2); top=tuple(x+1 for x in base); z=R(top); assert z>0
   total=0
   for bits in product(range(2),repeat=k):
    v=tuple(x+y for x,y in zip(base,bits))
    y=R(v)*prod(m[i][base[i]] for i in range(k) if not bits[i])
    assert y==D*prod(P[i][top[i]]+1-bits[i] for i in range(k))-A*prod(M[i][top[i]] for i in range(k))
    counts[0]+=1;total+=(-1)**(k-sum(bits))*y
    for j in range(k):
     if not bits[j]:
      assert y-z>=D*prod(P[i][top[i]] for i in range(k) if i!=j);counts[1]+=1
   assert total==(-1)**k*D;counts[2]+=1
  tail=(1,)*(k-2);v00=(1,1)+tail;v10=(2,1)+tail;v01=(1,2)+tail;v11=(2,2)+tail
  d=D*prod(P[i][1] for i in range(2,k));B=A*prod(M[i][v00[i]] for i in range(k))
  assert R(v00)*R(v11)-R(v10)*R(v01)==-d*B
  counts[3]+=1
print('weighted corners, lower bounds, cube sums, rectangle determinants:',*counts)
