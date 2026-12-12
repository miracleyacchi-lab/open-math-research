from fractions import Fraction as F
from itertools import product
from math import prod
from sympy import factorint
import json

counts = dict(known_upn=0, actual_edges=0, actual_paths=0, synthetic_paths=0,
              exact_ratio=0, first_edge_bounds=0, small_bottom_bounds=0,
              geometric_growth=0, critical_cut_identities=0, smooth_rows=0)

def path_check(q, multipliers, synthetic):
    p, A, C = q, 1, 0
    r, m = multipliers[0]*q-1, multipliers[0]
    for d, x in enumerate(multipliers, 1):
        old = p
        p, A, C = x*p-1, x*A, x*C+1
        assert p == A*q-C and 0 < C < A
        assert A*(q-1) < p
        counts['exact_ratio'] += 1
        assert p-1 >= 2*(old-1)
        counts['geometric_growth'] += 1
        for a,b in ((0,1),(1,3),(1,2),(3,4),(9,10)):
            # Raise the first-edge inequality to the b-th power.
            assert F(A**a,p**b) <= F(3,2)**b * F(m**a,r**b) / 2**((d-1)*(b-a))
            counts['first_edge_bounds'] += 1
            assert F(A**a,p**b) <= F(1,p**(b-a)*(q-1)**a)
            counts['small_bottom_bounds'] += 1
        counts['synthetic_paths' if synthetic else 'actual_paths'] += 1

for n in (6,60,90,87360,146361946186458562560000):
    ex = {int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e+1 for p,e in ex.items()) == 2*n
    counts['known_upn'] += 1
    P = {p for p,e in ex.items() if p>2 and e==1}
    R = {p for p,e in ex.items() if p>2 and e>=2}
    parent = {}
    edges = []
    for p in sorted(P):
        ch = [q for q in P if (p+1)%q==0]
        M = (p+1)//prod(ch)
        assert all(q in R or q==2 for q in factorint(M))
        counts['smooth_rows'] += 1
        for q in ch:
            assert q not in parent and q<p and (p+1)%(q*q)!=0
            parent[q] = p
            edges.append((p,q))
            assert M <= (p+1)//q
            counts['actual_edges'] += 1
    for q in P:
        ms=[]; x=q
        while x in parent:
            p=parent[x]; ms.append((p+1)//x); x=p
        if ms: path_check(q,ms,False)
    for B in (2,3,4,7,10,16,31,64,128,256,1024,16384,10**6):
        E=[(p,q) for p,q in edges if p>B]
        left=sum((F(p+1,p*q) for p,q in E),F(0))
        right=sum((F(1,q)+F(1,p*q) for p,q in E),F(0))
        assert left==right
        assert left <= F(4,3)*sum((F(1,q) for q in P),F(0))
        counts['critical_cut_identities'] += 1

# Synthetic integer chains: these verify identities, not prime existence or UPNs.
for q in (3,7,11,19,31):
    for ms in product((2,4,6,10,50), repeat=4):
        path_check(q,ms,True)
print(json.dumps(counts,sort_keys=True))
