"""Exhaustively check the residual format list, then validate the GF(4) replay subset."""
import json
from pathlib import Path
from math import ceil
M=[]
for a in range(5,10):
 for b in range(a,26):
  L=a+b-2; E=2*L+2; r=a*b-E
  for c in range(b+1,(a-1)*(b-1)):
   if not (c*(E+1)>(r-1)*L and c*E<=r*L):continue
   K=r-2*c;P=c-K;h=(P+K-1)//K
   ordinary=L>=17 and 2*h<=L-2
   overflow=L%2==1 and a>=7 and b>=9 and L>=18 and 2*h>L-2 and (a-3)*(b-3)>=L+7
   if not ordinary and not overflow:M.append((a,b,c))
G=[json.loads(s) for s in open("y2_finite_gale.log") if s.strip()]
A=set()
for x in G:
 a,b,c=(x[t] for t in 'abc');L=a+b-2; r=(a*b*c+L+c-1)//(L+c); E=a*b-r; d=E-L
 assert 4<=a<=b<c<(a-1)*(b-1) and E==2*L+2
 assert x['radial_rank']==r and x['gale_rows']==r-c and x['normal_rows']==(r-c)*E
 assert x['pair_normal_dim']==d and x['normal_array_rank']==x['normal_cols']==r*d
 A.add((a,b,c))
assert len(M)==17 and len(G)==len(A)==23 and set(M)<=A
print(json.dumps(dict(exact_complement=M,complement_rank_certificates=17,checked_total=23,rank_sum=sum(r['normal_array_rank'] for r in G))))
