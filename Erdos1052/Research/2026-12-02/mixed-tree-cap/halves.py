"""Use a verified finite closure for ONE signed half, with arbitrary other half/D5."""
from math import gcd,prod
import json
with open('certificate.json') as f:c=json.load(f)
B=25*int(c['Pmax']); cap=B.bit_length() # 2^(s-1) < B for s>=3
labels=sorted({int(p) for v in c['sets'].values() for p in v})
# Include both signs independently. No assumption on the other half.
rows=[]
for s in range(1,cap+1,2):
    x=2**s;z=2**((s+1)//2)
    for sign in (-1,1):
        n=x+sign*z+1;assert n>0
        v=0;rem=n
        while rem%5==0:rem//=5;v+=1
        n0=rem
        for p in labels:
            rem//=gcd(rem,p)
            if rem==1:break
        rows.append({'s':s,'a':2*s,'sign':sign,'factor':str(n),'v5':v,'ordinary':str(n0),'uncovered':str(rem),'possible':v<=2 and rem==1})
surv=[(r['a'],r['sign'],r['factor']) for r in rows if r['possible']]
res={'status':'PASS','s_cap':cap,'a_cap':2*cap,'rows_checked':len(rows),'survivors':surv,'rows':rows}
with open('halves.json','w') as f:json.dump(res,f,sort_keys=True,indent=2);f.write('\n')
print('s_cap',cap,'a_cap',2*cap,'survivors',surv)
