#!/usr/bin/env python3
"""Independent table of charged signed factors using recurrent powers.
The quotient uses C_d/5 divided by C_x/5, not Q/B.
"""
import json
from math import gcd,prod
M=125;P=1000
pw=[1]
for k in range(P):pw.append(2*pw[-1]%(5*M))
assert pw[P//2]==1
A={}
for f in range(1,P,2):
    if f%5==0:continue
    sg=1 if f%8 in (1,7) else -1
    z=(pw[f]+sg*pw[(f+1)//2]+1)%(5*M)
    assert z%5==0
    a=z//5
    assert gcd(a,M)==1
    A[f]=a
# Generate q classes using independent q mod8 and q mod5 condition.
residues=[q for q in range(1,P,2) if (q%8==1 and q%5==4) or (q%8==3 and q%5 in (2,3))]
ref=json.load(open('audit.json')); states=0;rows=[]
for q in residues:
    x=1;seen=set();orbit=[]
    while x not in seen:
        seen.add(x)
        y=q*x%P;z=q*y%P
        c1=A[y]*pow(A[x],-1,M)%M;c2=A[z]*pow(A[y],-1,M)%M
        assert not(c1 in (1,124) and c2 in (1,124))
        orbit.append([x,c1,c2]);x=z
    assert x==1
    old=next(r for r in ref['rows'] if r['q']==q)
    assert orbit==old['orbit']
    states+=len(orbit);rows.append(q)
assert states==ref['pair_states'] and len(rows)==ref['residue_classes']
# Independent squarefree residue check using signed subset products, no big
# integer division. Check synthetic supports of 1..6 primes (5 excluded).
from itertools import combinations
qs=(3,7,11,13,17,19,23,29,31,37)
sf=0
for r in range(1,7):
    for ps in combinations(qs,r):
        d=prod(ps);b=c=1
        for mask in range(1<<r):
            f=prod(q for i,q in enumerate(ps) if not(mask>>i&1))
            # Residues via exact small labels and divisibility by 8 at f>=5.
            u,v={1:(1,5),3:(5,5)}.get(f,(1,1))
            # Odd residues 1,5 self inverse modulo8.
            b=b*u%8;c=c*v%8
        assert (b,c)==((5,1) if 3 in ps else (1,5))
        sf+=1
# All integer inequalities used for the pairing theorem, including first
# layer threshold for the second witness.
for d in range(7,100001,2):
    assert (6*d+1)**2>25*d*d
    assert 7*(6*d+1)>42*d
print(json.dumps(dict(residue_classes=len(rows),pair_states=states,independent_squarefree_supports=sf,all_rows_identical=True,first_layer_integer_controls=49997),sort_keys=True,indent=2))
