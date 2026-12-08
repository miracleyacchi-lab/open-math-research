"""Independent integer-polynomial controls of the protected-truncation lemma."""
from math import gcd
from itertools import product
import json

def trim(a):
    while len(a)>1 and a[-1]==0: a.pop()
    return a
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: out[i+j]+=x*y
    return trim(out)
def divexact(a,b):
    a=a[:]
    out=[0]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b) and a!=[0]:
        s=len(a)-len(b)
        assert a[-1]%b[-1]==0
        c=a[-1]//b[-1]
        out[s]=c
        for j,v in enumerate(b): a[s+j]-=c*v
        trim(a)
    assert a==[0]
    return trim(out)
def val(a,x):
    z=0
    for c in reversed(a): z=z*x+c
    return z
def power_sub(a,k):
    b=[0]*((len(a)-1)*k+1)
    for i,c in enumerate(a): b[i*k]=c
    return b
def divs(n): return [d for d in range(1,n+1) if n%d==0]
phis={}
def cyclotomic(n):
    if n not in phis:
        p=[-1]+[0]*(n-1)+[1]
        for d in divs(n)[:-1]: p=divexact(p,cyclotomic(d))
        phis[n]=p
    return phis[n]
counts={"coprime_odd_pairs":0,"semigroup_coefficients":0,"four_factor_identities":0,
        "truncations":0,"odd_truncations":0,"protected_truncations":0,
        "integer_evaluations":0,"prime_power_compositions":0,"totient_partitions":0}
for u in range(3,32,2):
    for v in range(u+2,32,2):
        if gcd(u,v)!=1: continue
        d=(u-1)*(v-1)
        r=[0]*(d+1)
        for i in range(d//u+1):
            for j in range((d-i*u)//v+1): r[i*u+j*v]+=1
        assert max(r)<=1
        a=[r[i]-(r[i-1] if i else 0) for i in range(d+1)]
        nz=[x for x in a if x]
        assert a[0]==a[-1]==1
        assert nz==[(-1)**i for i in range(len(nz))]
        denominator=[1]+[0]*(u+v)
        denominator[u]-=1;denominator[v]-=1;denominator[u+v]+=1
        numerator=[1,-1]+[0]*(u*v)
        numerator[u*v]-=1;numerator[u*v+1]+=1
        assert mul(a,denominator)==trim(numerator)
        q=[(-1)**i*c for i,c in enumerate(a)]
        qu=[(-1)**i for i in range(u)]
        qv=[(-1)**i for i in range(v)]
        full=[1]+[0]*(u*v-1)+[1]
        assert mul(mul(mul([1,1],qu),qv),q)==full
        counts["coprime_odd_pairs"]+=1
        counts["semigroup_coefficients"]+=len(a)
        counts["four_factor_identities"]+=1
        for j in range(1,d+1):
            if not q[j]: continue
            p=[0]*j+q[j:]
            nnz=sum(c!=0 for c in p)
            counts["truncations"]+=1
            if nnz%2:
                assert val(p,1)%2==1
                counts["odd_truncations"]+=1
                for x in (5,25):
                    assert val(p,x)%2==1
                    counts["integer_evaluations"]+=1
            else:
                assert val(p,-1)==0
                divexact(p,[1,1])
                counts["protected_truncations"]+=1
                for x in (5,25):
                    assert val(p,x)%(x+1)==0
                    counts["integer_evaluations"]+=1
for p,q in [(3,5),(3,7),(5,7)]:
    for i,j in product(range(1,3),repeat=2):
        d=p**i*q**j
        scale=p**(i-1)*q**(j-1)
        assert power_sub(cyclotomic(2*p*q),scale)==cyclotomic(2*d)
        counts["prime_power_compositions"]+=1
        for k in [d,p**i,q**j]:
            assert sum(len(cyclotomic(2*s))-1 for s in divs(k))==k
            counts["totient_partitions"]+=1
print(json.dumps({"status":"PASS","counts":counts,
                  "limits":"Integer-polynomial checks only, no Subspace Theorem verification or H2 witness."},indent=2,sort_keys=True))
