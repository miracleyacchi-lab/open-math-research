"""Independent cross-check via exact product and lcm coverage."""
import json
from math import gcd,prod
with open('certificate.json') as f:c=json.load(f)
with open('halves.json') as f:h=json.load(f)
labels={int(p) for v in c['sets'].values() for p in v}
B=25*int(c['Pmax']); lim=1
while 2**lim<B:lim+=1
assert lim==h['s_cap']
surv=[];count=0
for s in range(1,lim+1,2):
    u=2**((s-1)//2);parts=(2*u*u-2*u+1,2*u*u+2*u+1)
    assert prod(parts)==2**(2*s)+1 and gcd(*parts)==1
    for sign,N in zip((-1,1),parts):
        n=N;v=0
        while n%5==0:n//=5;v+=1
        g=1
        for p in labels:
            q=gcd(n,p);g=g*q//gcd(g,q)
            if g==n:break
        row=h['rows'][count];count+=1
        assert (row['s'],row['sign'],int(row['factor']),row['v5'],int(row['ordinary']))==(s,sign,N,v,n)
        if v<=2:assert n//g==int(row['uncovered'])
        ok=v<=2 and n==g
        assert row['possible']==ok
        if ok:surv.append([2*s,sign,str(N)])
assert surv==h['survivors'] and count==h['rows_checked']
assert all(a<46 for a,_,_ in surv)
print(json.dumps({'status':'PASS','rows':count,'surviving_halves':surv,'scope':'one selected 3-free signed half, all multipliers in A; other half and D5 unrestricted'},indent=2))
