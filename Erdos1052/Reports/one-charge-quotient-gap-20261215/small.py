from sympy import factorint
from math import prod,gcd
import json
from functools import lru_cache
facts={}; cert={}
@lru_cache(None)
def prime(p):
    if p==2:return
    assert p>2
    f=factor(p-1)
    a=2
    while not(pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in f)):
        a+=1
        assert a<p
    cert[p]=a
@lru_cache(None)
def factor(n):
    f=tuple(sorted((int(p),int(e)) for p,e in factorint(n).items()))
    assert prod(p**e for p,e in f)==n
    for p,e in f:
        assert e>=1
        prime(p)
    facts[n]=f
    return f
from collections import Counter
valid=[]; count=0
for d in range(2,37):
    for t in range(3,80//d+1,2):
        if d*t>=80:continue
        count+=1; Q=(2**(d*t)+1)//(2**d+1)
        todo=[p for p,e in factor(Q) if p not in (2,5)];seen=set();s=Counter(dict(factor(Q)))
        while todo:
            p=todo.pop()
            if p in seen:continue
            seen.add(p); f=factor(p+1);s.update(dict(f));todo.extend(q for q,e in f if q not in (2,5))
        if s[5]==1 and all(s[p]==1 for p in seen):valid.append((d,t,Q,sorted(seen)))
print('pairs',count,'factorizations',len(facts),'Lucas witnesses',len(cert),'valid W=1',valid)
with open('small_certificate.json','w') as f:json.dump({'facts':facts,'cert':cert},f,separators=(',',':'),sort_keys=True)
