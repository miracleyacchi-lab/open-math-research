from itertools import combinations, product
from math import prod
from fractions import Fraction
import json
# Independent integer verification: do not import the primary code.
# Enumerate all short signed sums; when inclusion-minimal, verify degree-gap bound.
C={'minimal_zero_blocks':0,'degree_gaps':0,'paired_multiplier_identities':0,'marked_residue_scalar_identities':0}

def ell(x,b):
    k=0
    while x>=b: x//=b;k+=1
    return k

def gap(xs,b):
    deg=[];coeff=[]
    for x in xs:
        h=0;y=x
        while y%b==0:y//=b;h+=1
        deg.append(h);coeff.append(y)
    A=sum(map(abs,coeff)); ds=sorted(set(deg))
    for lo,hi in zip(ds,ds[1:]):
        z=sum(x for x,h in zip(xs,deg) if h<=lo)
        assert z and z%b**hi==0 and abs(z)<=A*b**lo
        assert hi-lo<=ell(A,b)
        C['degree_gaps']+=1
    assert ds[-1]-ds[0]<=(len(ds)-1)*ell(A,b)

units=sorted({s*2**h*5**w*3**j for s in (-1,1) for h in range(4) for w in range(3) for j in range(2)})
for xs in combinations(units,3):
    if sum(xs):continue
    assert all(x+y for x,y in combinations(xs,2))
    C['minimal_zero_blocks']+=1;gap(xs,2);gap(xs,5)
# Full reverse-order telescoping (distinct from primary pairing order).
for h,w in product(range(1,40),range(40)):
    if (h+w)%2==0:continue
    xs=[5]*w+[2]*(h-1)
    gs=[xs[i]*xs[i+1] for i in range(0,len(xs),2)]
    z=2*sum(((g-1)//3)*prod(gs[i+1:]) for i,g in enumerate(gs))
    assert 3*z==2**h*5**w-2
    C['paired_multiplier_identities']+=1
for p in (41,113,233,257,281,353):
    if p%3!=2:continue
    for a,b,c in product((7,19,31,79),repeat=3):
        R=a*b*c;d=(a-1)//3+a*((b-1)//3)+a*b*((c-1)//3)
        assert 3*d==R-1
        assert 3*(((p+1)//3)*R-d)==p*R+1
        C['marked_residue_scalar_identities']+=1
# Reconstruct the antichain terms directly, independent of recursive expansion.
M=(8,20,32)
vals=[(-1)**sum(mask)*prod(m for m,x in zip(M,mask) if not x) for mask in product((0,1),repeat=3)]
chosen=[5120,-640,-256,32,-160]
assert all(x in vals for x in chosen)
assert Fraction(sum(chosen),prod(M))==Fraction(4,5)
assert all(sum(s)!=0 for k in range(1,6) for s in combinations(chosen+[-4096],k))
print(json.dumps(C,sort_keys=True,indent=2))
