"""Independently enumerate M,q and verify the finite source exclusion."""
from math import gcd
import json
with open('certificate.json') as f:C=json.load(f)
with open('quotients.json') as f:Q=json.load(f)
B=25*int(C['Pmax']);D=0
while 2**D<B:D+=1
assert D==Q['degree_cap'] and Q['a_cap']==3*D//2
labels={int(p) for v in C['sets'].values() for p in v}; rows={ (r['M'],r['q']):r for r in Q['rows']}
surv=[];seen=set()
for q in range(3,D+2,2):
    for M in range(1,D//(q-1)+1):
        a=M*q;x=2**M
        N=sum((-1)**j*x**j for j in range(q))
        assert N*(x+1)==2**a+1 and N>2**((q-1)*M-1)
        v=0;n=N
        while n%5==0:n//=5;v+=1
        c=1
        for p in labels:
            g=gcd(n,p);c=c*g//gcd(c,g)
            if c==n:break
        r=rows[M,q];seen.add((M,q));assert (r['a'],int(r['Q']),r['v5'],int(r['ordinary']))==(a,N,v,n)
        if v<=2:assert n//c==int(r['uncovered'])
        ok=v<=2 and c==n;assert ok==r['possible']
        if ok:surv.append([a,q,M,str(N)])
assert seen==set(rows) and sorted(surv)==sorted(Q['survivors'])==[[6,3,2,'13']]
print(json.dumps({'status':'PASS','rows':len(seen),'survivors':surv},indent=2))
