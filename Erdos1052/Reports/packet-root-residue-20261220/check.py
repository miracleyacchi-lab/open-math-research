from collections import Counter
from math import gcd, prod

# Independent exact integer packet recurrence; no primality inference from samples.
def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n%p == 0:
            out[p] = out.get(p, 0)+1
            n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0)+1
    return out

Q = {}
for d in range(1, 2002, 2):
    div = prod(Q[c] for c in range(1,d,2) if d%c == 0)
    Q[d], rem = divmod(2**d+1, div)
    assert rem == 0 and Q[d] > 1
    if d == 1: continue
    fs = factors(d); rad = prod(fs); f = d//rad
    sf = all(v == 1 for v in fs.values())
    chi = lambda x: 1 if x%4 == 1 else -1
    S = -chi(f)*prod(chi(q)-1 for q in fs)//2
    assert Q[d]%8 == (3 if sf else 1)
    assert Q[d]%5 == pow(3,S,5)

# Test every possible residue, not actual UPN examples.
def packet_mod(q,r,f,m):
    x = pow(2,f,m)
    a = (x+1)*(pow(x,q*r,m)+1)
    b = (pow(x,q,m)+1)*(pow(x,r,m)+1)
    assert gcd(b,m) == 1
    return a*pow(b,-1,m)%m

R20 = [q for q in range(20) if q%4 == 3 and gcd(q,20)==1]
F20 = [f for f in range(20) if gcd(f,20)==1]
C20 = Counter()
for q in R20:
    for r in R20:
        for f in F20:
            y = packet_mod(q,r,f,25)+1
            assert y%5 == 0
            z = y%25 == 0
            assert z == ({q,r} == {11,19})
            C20["ge2" if z else "eq1"] += 1
assert C20 == {"eq1":112, "ge2":16}
R100 = [q for q in range(100) if q%4==3 and gcd(q,100)==1]
C100 = Counter()
for q in R100:
    for r in R100:
        y = packet_mod(q,r,1,125)+1
        assert y%5==0
        z = "ge3" if y%125==0 else "eq2" if y%25==0 else "eq1"
        C100[z]+=1
assert C100 == {"eq1":350,"eq2":40,"ge3":10}
# Exact packet valuations versus the half-order formula, including ramified cases.
def val(n,p):
    v=0
    while n%p==0:
        n//=p; v+=1
    return v
ps=[p for p in range(3,200,2) if factors(p)=={p:1}]
count=ramified=0
for p in ps:
    j=1
    while pow(2,j,p)!=1: j+=1
    c=j//2 if j%2==0 and (j//2)%2==1 else None
    for d,qval in Q.items():
        got=val(qval,p); want=0
        if c is not None and d%c==0:
            k=d//c
            if k==1: want=val(2**c+1,p)
            elif factors(k).keys()=={p}: want=1; ramified+=1
        assert got==want,(p,d,got,want)
        count+=1
print('1001 exact packets, 1000 mod comparisons; mod25: 128',dict(sorted(C20.items())), '; mod125: 400',dict(sorted(C100.items())), '; valuation:',count,'ramified:',ramified)
