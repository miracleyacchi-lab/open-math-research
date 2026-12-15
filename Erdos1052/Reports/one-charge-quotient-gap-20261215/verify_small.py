import json
from math import prod,gcd
from collections import Counter,deque
j=json.load(open('small_certificate.json')); f={int(n):dict(x) for n,x in j['facts'].items()}; a={int(n):v for n,v in j['cert'].items()}
primes={2}
for p in sorted(a):
    assert p>2 and all(q in primes for q in f[p-1]); assert prod(q**e for q,e in f[p-1].items())==p-1
    assert pow(a[p],p-1,p)==1 and all(gcd(pow(a[p],(p-1)//q,p)-1,p)==1 for q in f[p-1]); primes.add(p)
for n,z in f.items(): assert all(p in primes and e>0 for p,e in z.items()) and prod(p**e for p,e in z.items())==n
out=[];count=0
for N in range(6,80):
    for d in range(2,min(36,N//3)+1):
        if N%d or N//d%2==0:continue
        count+=1;Q,r=divmod(2**N+1,2**d+1);assert r==0
        c=Counter(f[Q]); todo=deque(p for p in c if p not in (2,5));seen=set()
        while todo:
            p=todo.popleft()
            if p in seen:continue
            seen.add(p)
            for q,e in f[p+1].items():
                c[q]+=e
                if q not in (2,5):todo.append(q)
        if c[5]==1 and all(c[p]==1 for p in seen):out.append((d,N//d,Q,sorted(seen)))
print('pairs',count,'factorizations',len(f),'Lucas witnesses',len(a),'valid W=1',sorted(out))
