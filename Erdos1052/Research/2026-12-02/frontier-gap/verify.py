"""Independent exact verifier: reconstruct ordinary supply by trial factorization.
No imports from audit.py; test input forests are read from forests.json.
"""
import json
from pathlib import Path
from fractions import Fraction
from math import prod
PTH=Path(__file__).resolve().parent
rows=json.loads((PTH/'forests.json').read_text())
res=json.loads((PTH/'verification.json').read_text())

def factors(n):
    d=2; out={}
    while d*d<=n:
        while n%d==0:
            out[d]=out.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1:out[n]=out.get(n,0)+1
    return out

def bound(B,r):
    k=0
    while 5**(k+1)<=B+1:k+=1
    return Fraction(2*r,B)+Fraction(8*(k+1)+5,B+1)

counts={'forests':0,'cutoffs':0,'total_gap':0,'discrete_e':0,'uniform_a':0,'grid_tail_checks':0,'prime_factorizations':0}
for P in rows:
    assert len(set(P))==len(P)
    supply={};split={}
    for p in P:
        assert p not in (2,5) and factors(p)=={p:1}
        f=factors(p+1);split[p]=f
        assert f.get(2,0)>=1
        for q,k in f.items():
            if q in (2,5):continue
            assert k==1 and q in P and q<p and q not in supply
            supply[q]=p
        counts['prime_factorizations']+=1
    counts['forests']+=1
    cutoffs=sorted({3,4,5,7,10,100,1000,*[2**m for m in range(2,22)],*[p-1 for p in P if p>=5],*P})
    for B in cutoffs:
        L={p for p in P if p<=B}
        roots={q for q in L if q not in supply or supply[q]>B}
        R=prod(roots);N=prod((2**split[p][2]*5**split[p].get(5,0) for p in L))
        assert Fraction(N,R)==Fraction(prod(p+1 for p in L),prod(L))
        outside=[p for p in P if p>B]
        inv=Fraction(sum(prod(outside)//p for p in outside),prod(outside))
        # Exact infinite grid sum by t-slicing, rather than the looser theorem.
        k=0
        while 5**(k+1)<=B+1:k+=1
        grid=Fraction(1,4*5**k)
        for t in range(k+1):
            j=1
            while 2**j*5**t<=B+1:j+=1
            grid+=Fraction(2,2**j*5**t)
        exact_grid_bound=Fraction(2*len(roots),B)+4*grid
        assert inv<=exact_grid_bound<=bound(B,len(roots))
        rem=sum(split[p].get(5,0) for p in outside)
        assert inv<=Fraction(2*(len(roots)+rem),B)+Fraction(8,B+1)
        counts['grid_tail_checks']+=1;counts['cutoffs']+=1
for R in range(1,81):
    for N in range(1,2*R):
        d=2*R-N
        eligible=[e for e in range(1,13) if (2*R-N)*5**e>N]
        for e in eligible:
            z=5**e
            # All comparisons here use integers; no ratio formula from audit.py.
            u=2*R*z-N*(z+1)
            assert u>0 and u*(2*R+1)>=d*(z+1)
            assert (2*5**eligible[0])*(z+1)<=2*z*(5**eligible[0]+1)
            assert eligible[0]==1 or 2*R*5**(eligible[0]-1)<=N*(5**(eligible[0]-1)+1)
            counts['total_gap']+=1;counts['discrete_e']+=1
            for a in (1,3,6,12):
                # Ftotal=2*2^a*5^e/((2^a+1)(5^e+1)).
                if N*(2**a+1)*(z+1)>2*R*2**a*z:continue
                # Exact delta=2*z/((z+1)*(2^a+1)); 2^a<2/delta.
                assert 2**a*z<(z+1)*(2**a+1)
                counts['uniform_a']+=1
for name in ('forests','cutoffs','total_gap','discrete_e','uniform_a'):
    assert counts[name]==res['counts'][name],name
D=res['demonstration']; P=[3,7,11,13,19,37,79,109,157,313]
F=Fraction(prod(p+1 for p in P),prod(P));B=D['B']
U=bound(B,4); delta=Fraction(2*5**41,5**41+1)-F-2*U
eta=2-F-2*U
assert F==Fraction(D['F']) and 2*U==Fraction(D['new_tail_bound_for_abundance'])
assert delta==Fraction(D['delta_e_ge_41']) and eta==Fraction(D['eta'])
assert 2**10<2/delta<2**11 and 5**5<6/eta<5**6
assert Fraction(4*(16+1)**2+8,B)>=2-F
# Independent exhaustive leaf classification via factoring every integer p+1,
# not enumeration of exponent pairs. No presumed leaf-count bound.
leaves=[]
for p in range(3,B+1,2):
    if p==5:continue
    f=factors(p+1)
    if set(f)<= {2,5} and factors(p)=={p:1}:leaves.append(p)
C=res['broad_cutoff'];assert leaves==C['leaves'] and len(leaves)==19
# Infinite grid formula checked independently with powers and geometric tails.
k=0
while 5**(k+1)<=B+1:k+=1
grid=Fraction(1,4*5**k)
for t in range(k+1):
    limit=(B+1)//5**t
    h=max(1,limit.bit_length())
    assert 2**h*5**t>B+1
    grid+=Fraction(1,2**(h-1)*5**t)
assert grid==Fraction(C['grid'])
U=Fraction(4*len(leaves),B)+8*grid
T=Fraction(2*5**41,5**41+1)
assert U==Fraction(C['uniform_tail']) and T-U-Fraction(2,2**14)==Fraction(C['threshold'])
assert 2**11<2/(T-F-U)<2**12
relaxed=C['relaxed_prefix'];claims={}
for p in relaxed:
    assert factors(p)=={p:1}
    for q,m in factors(p+1).items():
        if q in (2,5):continue
        assert m==1 and q in relaxed and q not in claims
        claims[q]=p
RF=Fraction(prod(p+1 for p in relaxed),prod(relaxed))
assert RF==Fraction(C['relaxed_F']) and Fraction(C['threshold'])<RF<2
out={'status':'PASS','counts':counts,'demonstration_caps':{'a':10,'X':5,'unrestricted_frontier_count_a':11},'leaf_classification_candidates':(B-1)//2,'scope':'independent integer/rational regression, not exhaustive H2 search'}
(PTH/'independent.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps(out,indent=2,sort_keys=True))
