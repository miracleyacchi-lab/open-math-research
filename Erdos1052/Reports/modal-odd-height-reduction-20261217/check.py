from fractions import Fraction as F
from math import gcd, prod

# Method A: direct modular enumeration of every possible edge type.
# At modulus 3, E is even, A/B are odd heights 1/3 mod 4.
for r in (1, 2):
    for h in range(1, 17):
        y = (pow(2, h, 3)*r-1)%3
        assert (y != 0) == ((r == 1) == (h%2 == 1))
        if y: assert y == 1
allowed = {1:{(1,'A'),(2,'B')}, 2:{(3,'A')},
           3:{(3,'B')}, 4:{(2,'A'),(1,'B')}}
for r in range(1,5):
    got = {((k*r-1)%5,t) for k,t in [(2,'A'),(3,'B')] if (k*r-1)%5}
    assert got == allowed[r]
rank={4:0,1:1,2:2,3:3}
assert all(y==r or rank[y]>rank[r] for r in allowed for y,t in allowed[r])
assert all(len([t for y,t in allowed[r] if y==r])<=1 for r in allowed)
print('PASS mod3, mod5 exact transition table')

# Method B: independently enumerate modulo 15, including even heights.
# 2^h depends only on h mod 4 modulo 15.
vertices=[r for r in range(15) if gcd(r,15)==1]
for a in range(1,26,4):
    for b in range(3,28,4):
        H=[a,b,2,4]
        edges={r:[((r*2**h-1)%15,h) for h in H if gcd(r*2**h-1,15)==1] for r in vertices}
        # Transitive closure by Boolean matrix; no mixed cyclic component.
        reach={(r,s) for r in vertices for s,h in edges[r]}
        for k in vertices:
            reach |= {(r,s) for r in vertices for s in vertices if (r,k) in reach and (k,s) in reach}
        assert all(r==s for r,s in reach if (s,r) in reach)
        assert all(sum(s==r for s,h in edges[r])<=1 for r in vertices)
        assert all(h%2 for r in vertices for s,h in edges[r] if s==r)
print('PASS independent mod15 graph, 49 representative pairs')

# Affine maps modulo a starting odd prime are permutations even if k-1 is not a unit.
for p in (3,5,7,11,13,17,19,23,31,41):
    for h in range(1,13):
        k=2**h
        z=0
        for j in range(1,p+1):
            z=(k*z-1)%p
            if z==0: break
        assert z==0 and j<=p
        # independent direct closed form, integer division is exact
        assert (-(k**j-1)//(k-1))%p==0
print('PASS 120 affine return checks')

# Uniform path tail: direct exact product and independent telescoping majorant.
for B in (3,10,31,100):
    for z in range(B+1,B+20):
        xs=[z]
        for k in (2,4,2,8,16,2): xs.append(k*xs[-1]-1)
        direct=prod(F(x+1,x) for x in xs)
        telescoping=F(xs[0]+1,xs[0]-1)*F(xs[-1]-1,xs[-1])
        assert direct<=telescoping<=F(B+2,B)
print('PASS 76 rational path cap checks')
