from fractions import Fraction as F
from itertools import combinations
from math import prod

def primes(n):
    out=[]
    for p in range(2,n+1):
        if n%p==0 and all(p%r for r in range(2,p)):
            out.append(p)
    return out

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

counts=[0,0,0,0]
for b in (1,2,4):
    Q={}; vals={}; groups={}
    for d in range(1,122,2):
        num=5**(b*d)+1
        den=prod(Q[t] for t in divisors(d) if t<d)
        assert num%den==0
        Q[d]=num//den
        ps=primes(d); r=prod(ps); m=d//r; s=(-1)**len(ps)
        deg=sum(1 for t in range(1,d+1) if all(t%p for p in ps))
        v=F(Q[d],5**(b*deg)); vals[d]=v
        x=F(1,5**(b*m))
        formula=prod((1+x**prod(c))**(s*(-1)**len(c)) for k in range(len(ps)+1) for c in combinations(ps,k))
        assert v==formula and F(3,4)<=v<=F(4,3)
        z=Q[d]
        for p in (2,5):
            while z%p==0:z//=p
        assert z>1
        counts[0]+=1
        groups.setdefault((m,s),[]).append(d)
        for B in (3,5,11):
            c=m*prod(p for p in ps if p<=B)
            if any(p>B for p in primes(m)):continue
            sign=(-1)**sum(p>B for p in ps)
            eta=x**(B+1)/(1-x)
            assert 1-eta<=v/vals[c]**sign<=1/(1-eta)
            counts[1]+=1
    for (m,s),ds in groups.items():
        for u,v in combinations(ds,2):
            ell=min(set(primes(u))^set(primes(v)))
            ratio=vals[u]/vals[v]
            assert max(ratio,1/ratio)>=1+F(1,2*5**(b*m*ell))
            counts[2]+=1
for v in range(3,202,2):
    ds=divisors(v)
    for d in ds[1:]:
        ps=primes(d); m=d//prod(ps)
        def vp(z,p):
            k=0
            while z%p==0:k+=1;z//=p
            return k
        k=min(3,len(ps)); selected=ps[:k]
        count=sum(all(vp(t,p)==1+vp(m,p) for p in selected) for t in ds)
        assert count*prod(vp(v,p)+1 for p in selected)==len(ds)
        assert count*2**k<=len(ds)
        counts[3]+=1
print('PASS normalized, tail, separation, divisor-count:',*counts)
