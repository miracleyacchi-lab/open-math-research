"""A single full top quotient; no restriction on its complement or D5."""
import json
from math import gcd
with open('certificate.json') as f:C=json.load(f)
B=25*int(C['Pmax']); D=B.bit_length(); Amax=3*D//2
labels=sorted({int(p) for v in C['sets'].values() for p in v})
rows=[]
for a in range(3,Amax+1):
    for q in range(3,a+1,2):
        if a%q:continue
        m=a//q
        if (q-1)*m>D:continue
        N=(2**a+1)//(2**m+1);assert (2**m+1)*N==2**a+1
        v=0;n=N
        while n%5==0:n//=5;v+=1
        rem=n
        for p in labels:
            rem//=gcd(rem,p)
            if rem==1:break
        rows.append({'a':a,'q':q,'M':m,'Q':str(N),'v5':v,'ordinary':str(n),'uncovered':str(rem),'possible':v<=2 and rem==1})
surv=[(r['a'],r['q'],r['M'],r['Q']) for r in rows if r['possible']]
with open('quotients.json','w') as f:json.dump({'status':'PASS','degree_cap':D,'a_cap':Amax,'rows_checked':len(rows),'survivors':surv,'rows':rows},f,indent=2,sort_keys=True);f.write('\n')
print('cap',Amax,'rows',len(rows),'survivors',surv)
