"""Integer/rational controls for aggregate frames and the small-d junction.
This is not a tangent-rank computation or general-proof verifier.
"""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import combinations

a0=10**6
assert 45**40 > a0**3*factorial(40)
assert Q(14,100)*Q(48,100)/2 > Q(45,1000)*Q(708,1000)
assert Q(45,100)*Q(48,100)*200*Q(199,100) > 41*Q(1003,1000)*Q(1021,1000)
assert 1-Q(1,2)*(Q(1008,1000)+Q(1013,1000)*Q(2,100))-Q(1,a0)>Q(48,100)
assert Q(201,100)*Q(301,1000)*Q(708,1000)+Q(289,1000)**2/4<Q(46,100)
assert Q(2)*Q(1003,1000)*Q(102,100)*Q(14,100)/Q(998,1000)<Q(289,1000)
print("aggregate constants at threshold: PASS")

def connected(k):
    # Worst r-1 = 2k+1. Arithmetic structure only, not genericity.
    sets={frozenset(s) for s in combinations(range(2*k+1),k)}
    frontier=[sets.pop()]
    while frontier:
        S=frontier.pop()
        extra=[t for t in sets if t.isdisjoint(S)]
        frontier.extend(extra)
        sets.difference_update(extra)
    assert not sets
for k in range(2,7):
    connected(k)
print("disjointness controls k=2..6: PASS")

counts=[0]*4
for a in [10**6,10**6+1,10**7,10**9]:
    for b in [(a*a+119)//120, (a*a+119)//120+1, 9*a*a//20-1, 9*a*a//20]:
        assert 120*b>=a*a and 20*b<=9*a*a
        for d in range(1,200):
            L=a+b-2
            E=L+d
            k,e=divmod(E,d)
            r=a*b-E
            h=(r*d+E-1)//E
            assert r*d<=h*E
            if not e:
                counts[0]+=1
                assert h*k>=r
            elif d==2:
                counts[1]+=1
                assert k+2<=b and r>=2*k+2
                assert 2*max(0,r-h*k)<=h
            elif e==1:
                counts[2]+=1
                assert k>d*d and 2*k+1<=b
            else:
                counts[3]+=1
                q,j=divmod(d-e,e)
                assert 2<=e<=min(a-3,b-d-1)
                assert k>d*d>e*j and 1+k*(1+q+int(j>0))<=b
print("low-d endpoints by e=0, odd-E d=2, other e=1, e>=2:",counts)
print("PASS: arithmetic and finite graph connectivity only")
