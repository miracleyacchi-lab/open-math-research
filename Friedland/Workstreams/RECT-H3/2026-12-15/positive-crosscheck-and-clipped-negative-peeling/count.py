from collections import Counter
from math import ceil
from fractions import Fraction
import json
out=[];counts=Counter();by=Counter()
# t=3,d=1..5,R<3c, also d6 cannot n>0. use G33 a>=15 L>=1000, small a threshold exact per class
ray={(a,d,n):start for t,a,d,n,lo,start,step,k in json.load(open('ray_thresholds.json')) if t==3}
for L in range(12,1000):
 for a in range(7,L//2+2):
  b=L+2-a
  if a>=15 and L>=60:continue
  if a>b:continue
  for d in range(1,6):
   E=3*(L-2)+d;R=a*b-E
   if not(0<E-3*(L-2)<L-6):continue
   # floor abL/(L+c)=E
   lo=max(b+1,a*b*L//(E+1)-L+1,R//3+1); hi=min((a-1)*(b-1)-1,a*b*L//E-L)
   for c in range(lo,hi+1):
    n=3*c-R
    counts['initial']+=1
    if a<15 and L>=ray.get((a,d,n),100000):counts['G33 individual']+=1;continue
    if c==L or (c<L and b<=3*a):counts['short axis']+=1;continue
    # ac>=300b²
    if a*c>=300*b*b:counts['Gale high axis']+=1;continue
    out.append((a,b,c,L,d,n));by[a]+=1
print(counts,len(out)); print('by a',by.most_common(20));print('a>=15',sum(x[0]>=15 for x in out))
json.dump(out,open('cases.json','w'))
assert counts==Counter({'initial':41972,'G33 individual':34036,'short axis':69})
assert len(out)==7867
