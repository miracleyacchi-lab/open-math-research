from fractions import Fraction as F
from math import gcd
from random import Random
from collections import Counter
def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]
def mu(n):
    s=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p;s=-s
            if n%p==0:return 0
        p+=1
    return -s if n>1 else s
def phi(n):return sum(gcd(i,n)==1 for i in range(1,n+1))
def rad(n):return n if n==1 else __import__('math').prod(p for p in divisors(n) if p>1 and len(divisors(p))==2)
def prod(xs):
    r=F(1)
    for x in xs:r*=x
    return r
def cell(b,g,h):
    return prod(F(b**(g*d)+1)**mu(h//d) for d in divisors(h))
def norm(b,g,h):return cell(b,g,h)/b**(g*phi(h))
def v2(n):
    return (n&-n).bit_length()-1
counts=Counter()
for b in (2,5):
  for f in range(1,81):
    for t in range(1,81):
      same=v2(f)==v2(t); g=gcd(f,t)
      for n in (f,t):
        r=g if same else 2**v2(n); M=n//r
        cs=[h for h in divisors(M) if not same or h!=1]
        assert prod(cell(b,r,h) for h in cs)*(b**g+1 if same else 1)==b**n+1
        for h in cs:
          m=r*h//rad(h);x=F(1,b**m)
          assert cell(b,r,h)>1
          assert norm(b,r,h)==prod((1+x**d)**mu(rad(h)//d) for d in divisors(rad(h)))
        counts['factorizations']+=1
      if same: assert gcd(f//g,t//g)==1
rng=Random(1052)
for _ in range(3000):
    A,B=rng.randint(1,8),rng.randint(1,8)
    parts=[set() for _ in range(A+B)]
    for p in range(3,101):
        if rng.random()<.6:parts[rng.randrange(A)].add(p)
        if rng.random()<.6:parts[A+rng.randrange(B)].add(p)
    us=set().union(*parts[:A]);vs=set().union(*parts[A:])
    for cutoff in (20,100):
        adj=[set() for _ in parts]
        for i in range(A):
          for j in range(A,A+B):
            if any(p<=cutoff for p in parts[i]&parts[j]):adj[i].add(j);adj[j].add(i)
        assert sum(map(len,adj))//2<=len(us&vs)
        rem=set(range(A+B)); groups=[]
        while rem:
            todo=[rem.pop()];G=set(todo)
            while todo:
                for j in adj[todo.pop()]&rem:rem.remove(j);todo.append(j);G.add(j)
            groups.append(G)
        total=Counter()
        for G in groups:
            u=set().union(*(parts[i] for i in G if i<A));v=set().union(*(parts[i] for i in G if i>=A))
            assert prod(F(p+1,p) for p in u)/prod(F(p+1,p) for p in v)==prod(F(p+1,p) for p in u-v)/prod(F(p+1,p) for p in v-u)
            total.update(u^v)
        for p in us|vs:
            if p<=cutoff or cutoff==100:assert total[p]==int(p in us^vs)
            else:assert total[p]<=2
        counts['synthetic_graphs']+=1
for _ in range(1000):
    M,N=rng.randrange(1,120,2),rng.randrange(1,120,2)
    if gcd(M,N)!=1: continue
    signed=[(sg,h) for sg,n in ((1,M),(-1,N)) for h in divisors(n) if h>1 and rng.random()<.7]
    if not signed:continue
    k=Counter()
    for sg,h in signed:
        for d in divisors(h):k[d]+=sg*mu(h//d)
    g=(8*len(signed)).bit_length();x=F(1,2**g)
    R=prod(norm(2,g,h)**sg for sg,h in signed)
    assert R==prod((1+x**d)**c for d,c in k.items())
    for sg,h in signed:
        if not any(s==sg and j!=h and j%h==0 for s,j in signed):
            assert k[h]==sg
    d0=min(d for d in k if k[d])
    # exact weaker consequence of proved logarithmic half-gap
    assert abs(R-1)>=x**d0/4
    counts['signed_coefficient_tests']+=1
print(dict(sorted(counts.items())))
print('PASS. Factorization and synthetic graph identities only; no H2 existence or universal proof by testing.')
