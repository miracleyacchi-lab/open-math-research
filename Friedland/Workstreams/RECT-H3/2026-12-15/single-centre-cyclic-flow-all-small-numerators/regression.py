"""Independent exact cut check on sampled blocks, not the proof of general parameters."""
import random,math
from itertools import combinations
rng=random.Random(5915); tested=0;counts={}
for i in range(250000):
 a=rng.randint(4,35);b=rng.randint(a,3*a);L=a+b-2
 c=rng.randint(L+1,(a-1)*(b-1)-1)
 R=(a*b*c+L+c-1)//(L+c);E=a*b-R
 G=math.gcd(R,c);T=R//G;v=c//G
 if not (T<=min(a,10) and (v>=2 or T*L-E>=T*(T-1))):continue
 M=[R//a+(h<R%a) for h in range(a)];K=[b-m for m in M]
 for j in {0,rng.randrange(G),G-1}:
  A={(j*T+k)%a for k in range(T)}
  D=[max(0,(v-(g in A))*K[g]-(T-(g in A))) for g in range(a)]
  for x in range(T+1):
   for H in map(set,combinations(A,x)):
    rhs=sum(M[h]-1 for h in A-H)
    lhs=sum(max(0,D[g]-(x-(g in H))*(K[g]-1)) for g in range(a))
    assert rhs>=lhs,(a,b,c,T,v,A,H,rhs,lhs)
  tested+=1
 counts[v]=counts.get(v,0)+1
 if tested>=3000:break
print('PASS sampled block checks',tested,'format draws by denominator',counts)
