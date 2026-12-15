from math import ceil
from collections import Counter
from heapq import heapify,heappop,heappush
examples=[(40,40,222,5),(40,40,498,2),(40,40,356,3),(40,40,368,3),(40,40,273,4),(40,41,284,4),(40,40,228,5),(184,184,4696,6),(184,184,4776,6),(236,236,6780,7),(236,236,6879,7)]
for a,b,c,s in examples:
 L=a+b-2;t=s+1;R=(a*b*c+L+c-1)//(L+c);E=a*b-R;sig=R*L-c*E
 J=t*L-E;W=s*(s-1);q,rho=divmod(L,J);G=J-rho;u=t*c-R;v=c-u
 assert 4<=a<=b<c<(a-1)*(b-1) and s*L<E<t*(L-t+1)
 assert 0<rho<J and u<=c*J//L and u>J and 0<=sig<L+c
 P0=q*W+rho;P1=(q+1)*W-G
 if G<=(q+1)*W and 3*u<=2*c:
  kind='A';k=(u*rho+J-1)//J
 else:
  kind='B';k=min(u,c-q*u)
  assert P1<0 and (u-k)*P0<=c*W and (s==2 or P0%2==0 or 3*(u-k)<=2*c)
 Z=u-k
 assert 0<=k<=u and (q-1)*u+k<=v
 D=[P0]*Z+[max(0,P1)]*k;assert sum(D)<=c*W
 odd=[i for i,p in enumerate(D) if p%2]
 if kind=='B' and Z<=2:
  for i in odd:D[i]+=1
  odd=[]
 elif len(odd)%2:D[odd.pop()]+=1
 B=len(odd)//2
 for i in odd:D[i]-=1
 assert all(p>=0 and p%2==0 for p in D)
 bins=[p//2 for p in D];waste=c*W//2-sum(bins)-B
 assert waste>=0
 # Place each complete short packet into a large bin; if there is
 # just one bridge, avoid endpoints. For >=2, use distinct first two bins.
 T=W//2-1; places=[]
 if T:
  for j in range(B):
   i=next(i for i in range(Z) if bins[i]>=T and (B!=1 or i not in odd) and (j!=1 or i!=places[0]))
   bins[i]-=T;places.append(i)
  if B>=2:assert len(set(places))>=2
 # The remaining full packets are all same list. Heap verify descending allocation.
 heap=[-p for p in bins]+[-waste];heapify(heap)
 for z in range(s-1,0,-1):
  for i in range(c-B):
   V=-heappop(heap);assert V>=z;heappush(heap,-(V-z))
 assert not any(heap)
 print((a,b,c,s),kind,'G',G,'old',q*W+2,'u',u,'Z',Z,'bridges',B,'sigma',sig,'PASS')
