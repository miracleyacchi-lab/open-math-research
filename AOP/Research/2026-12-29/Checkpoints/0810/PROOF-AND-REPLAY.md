# Infinite q-ary coded perfect families with true second-order donor bridges

PAPER general construction using the elementary GenericCoreDonorLower probe theorem (arbitrary actual independent core counts) and HigherWordDonorTransfer (literal higher-order donor cancellation, separated core-label classes). This is an exact infinite family with growing minimum dimension and an arbitrarily large number of true physical axes, not a fixed small-format search or invocation of a preexisting ordinary classification. No Lean/H3 changes. No claim of all arbitrary formats.

## 1. Parameters and exact perfect density
Take any prime power Q≥5 and any integer s with 5≤s≤Q+1. The finite field is used ONLY to index actual physical basis labels and translate combinatorial word patterns; every rank-open and all actual tangent and conormal arguments are over characteristic zero (C). All of the s selected original physical extra factors have vector dimension Q. Additional passive actual factors e_1,...,e_l≥2 are arbitrary, empty list allowed, subject only to the explicit H total capacity below. Put H1=s(Q−1), H0=Σ(e_i−1), H=H1+H0, P=Q^s∏e_i. Set t=Q² and three core dimensions
    a=2t+1, b=2t−1, L=a+b−2=4t−2,
    c=(t−1)(L+H).
Let core ambient N0=ab c, affine dimension D0=L+c. Let
    r0=ab−4t=4t²−4t−1, g0=L+H.
Require the simple owner-slot capacity
    (Q+2) g0−1 ≤ r0.                         (Cap)
With no passive factors this holds automatically because s≤Q (even s=Q+1 would give H≤Q²−1), g0≤5Q²−3, and 5(Q+2)Q² < 4Q⁴−4Q²−1 for Q≥5. With actual passive factors this is an explicit bound on their sum H0, not a fixed-list asymptotic claim. For any prescribed finite passive list, choose Q sufficiently large to meet it. The main s can grow up to Q+1; all selected extra and core dimensions grow with Q. In particular arbitrary minimum lower bound and arbitrarily many physical factors can be realized by taking Q sufficiently large and s prescribed ≥5 (and passive choices if wanted).

Note the exact identity
    D0+H=t g0,   t r0+1=(t−1)ab,
hence N0=(r0+1/t)(D0+H). We will put r0+1 owners at exactly a fraction 1/t of actual words and r0 at the others, giving r=P r0+P/t an integer and r(D0+H)=P N0 exactly. This is genuinely perfect, not a nonperfect adjacent claim.

## 2. Elementary actual core independence at both counts
For any actual three-factor format (a,b,c) and integer p≤c and p≤ab−(a+b−2), p true generic affine tangents are independent by an elementary physical C-coordinate specialization. Choose p distinct C coordinate vectors at the marks, and generic actual first-two pure radials x_i independent in a×b. All C-arms give their span S in each of c actual C slices, dim p. In owned slice i the true AB tangent adds the a+b−2 nonradial directions modulo S; this follows because the other p−1 pure products project generically independently modulo the actual AB tangent (dimension a+b−1) under p−1≤ab−(a+b−1). True pure products span that quotient, so the finite simultaneous actual rank opens meet. Unowned slices only need S. Total rank p(c+a+b−2) exactly independent. This proof needs no prior generic-rank classification.

Here p=r0 or r0+1. Both satisfy p≤ab−L since ab−L=4t²−4t+1, and p≤c since r0+1=4t(t−1), c=(t−1)(4t−2+H) and H≥5(Q−1)>2. Therefore the GenericCoreDonorLower actual elementary central-rank and probe theorem applies at all words, entirely without CP0773 or earlier ordinary rank assumptions.

## 3. Physical code marking, exact high/low demands
Index coordinates of the s selected physical extra factors by 𝔽_Q; indexing a physical basis by a finite field is purely combinatorial, the tensors are over C. Choose s nonproportional nonzero vectors h_1,...,h_s in 𝔽_Q², with h_1=(1,0), h_2=(0,1), possible since there are Q+1 projective directions. Define the linear code
    Ccode={u∈𝔽_Q^s : σ(u):=Σ_j u_j h_j=0}.
Its dimension is s−2; each nonzero codeword has Hamming weight≥3 (no zero column, no proportional columns). Every syndrome σ∈𝔽_Q² occurs and its coset has Q^{s−2} words.

For each fixed passive coordinate word, mark HIGH precisely the code words, with r0+1 owners. Mark all other words LOW with r0 owners. This gives the promised fraction 1/t high. A distance-one nonzero syndrome is uniquely α h_j for some j and α∈𝔽_Q\{0}, hence H1 such syndromes, each having a unique weight-one leader αe_j. Every other nonzero syndrome σ=(x,y) has x,y≠0 (h1,h2 present), and has prescribed weight-two leader x e1+y e2. Thus every low word is assigned to exactly one high by subtracting that chosen leader within the SAME passive word. There are t−1−H1 distance-two syndromes; under s≤Q this is positive. This assignment is equivariant under addition of codewords and does not fuse any actual factors.

For a high word, all H1 active-axis neighbors are low by distance3 code property; its H0 true passive neighbors are high (same selected codeword, other passive coordinate). Thus incoming owner count is H r0+H0. A distance-one low has exactly one high active-axis neighbor (two would give code distance≤2), and all its passive neighbors low. It receives H r0+1. A distance-two low receives H r0 (no high neighbors). Central core ranks by §2 and the elementary actual probe theorem yield exact gaps:
    G_high=g0−D0−H0 <0,   G_low1=g0−1,   G_low2=g0.
Indeed G_w=N0−r_w D0−I_w with N0=(r0+1/t)(D0+H). Every high has actual kernel dimension
    K_high=D0+H0−g0=(t−1)g0−H1.
Its assigned H1 distance-one and t−1−H1 distance-two low targets demand exactly
    H1(g0−1)+(t−1−H1)g0=(t−1)g0−H1=K_high.
Thus global capacities balance EXACTLY to a perfect tangent count, not a rounded density.

## 4. Physical higher-order donor assignments shared over the whole actual code
For each high codeword w (and fixed passive coordinates), use the following translated patterns, one independent actual transfer unit per requested low conormal dimension. Actual additions to coordinates are just field-index changes of physical basis labels; a physical rate motion toward the resulting coordinate vector is as in HigherWordDonorTransfer.

* Singleton syndrome α h_j, target w+αe_j. Use a mover owner at w+α e_(j+1) where j+1 is cyclic modulo s (different axis). This is an incoming physical neighbor along the off-axis j+1, and target differs from that mover in axes j,j+1, so it is safely distant. Assign g0−1 such units, each distinct actual owner in that mover word. Move its jth physical factor to target index, first-order only; no donor copies.
* Non-single syndrome (x,y), target w+x e1+y e2 with x,y nonzero. Use mover at w+x e3, donors at w+x e1+y e4 and w+y e2+x e5. These are actual words; axes1,2,3,4,5 are all distinct because s≥5. Mover is a true off-axis incoming neighbor of w along axis3. Move this owner in actual axes1 and2. Its incoming axis3 replacement expands into initial radial, two intermediate radial words w+x e1 and w+y e2, and the second-order final word. The two donor labels are immobile actual duplicates of THIS mover's ABC triple, and their literal single-axis4 and5 replacement columns give those first-order intermediate radials, respectively; cancel them exactly by the donor theorem. Assign g0 such units, with distinct owner and donor labels (one three-member duplicate class per unit).

In every distance2 unit the three class word offsets have pairwise DISJOINT supports of sizes1,2,2, hence their pairwise Hamming distances are3,3,4, irrespective of actual nonzero field values. Each remains distant from its target (source mover at dist3; each donor at dist2 from target). The distance1 case is a one-label class. Source privacy relative to all chosen highs holds: a mover is Hamming distance1 from its source high, and all OTHER high words in the same passive fiber differ from that high by at least3 selected-axis coordinates (code min distance3). Any other high in a different passive fiber differs also in passive labels; if same selected codeword its distance to mover is at least2, and if different codeword at least3−1 plus passive difference. Therefore no mover appears in another selected high word's central tangent slots. All actual core labels of duplicate classes independent across classes; their members may be exactly equal as allowed by the true separation lemma, and all low probes have distinct classes invisible in their closed neighborhoods.

## 5. Global simultaneous owner-slot capacity; no interference from translating the pattern
The code translations make the slot budget exact and uniform over actual cosets. For any fixed word offset u, the translated set {w+u : w∈Ccode} is precisely the coset with syndrome σ(u), and crosses each word of that coset ONCE. Thus a role in the above pattern contributes its units per word of exactly its offset coset, not a multiplied count by the number of highs. This remains true separately in every actual passive fiber; all chosen movers and donors stay inside their own passive fiber, and distinct slots between fibers are automatic.

Count all purposes in any one actual word (movers and BOTH donors):
* Singleton movers: the mapping α h_j↦α h_(j+1) is a bijection of the H1 singleton syndromes since the columns are projectively distinct, so at most g0−1 labels per word from those movers.
* Distance2 movers: the chosen offset syndrome is x h3. For any fixed syndrome, at most one x≠0 is possible; at most Q−1 choices of y form nonsingle syndromes. Thus at most (Q−1)g0 mover labels per word.
* First donors: (x,y)↦x h1+y h4 is injective because h1,h4 independent, so at most g0 donor labels per word.
* Second donors: (x,y)↦y h2+x h5 similarly injective, at most g0 labels per word.
Adding, any word needs at most (Q+2)g0−1 actual owner slots for all these distinct roles, which is ≤r0 by (Cap) and hence ≤its actual prescribed population. Assign distinct owner labels to all roles arbitrarily within each word (e.g. deterministic increasing slot counters). No class shares a label with another, no donor moves. Thus every chosen role pattern is simultaneously realized by existing physical owner slots, including when different patterns translate into the same word. Cores of all remaining owners are freely variable singleton classes.

## 6. Exact simultaneous transfer and all ranks
The elementary actual core independence from §2 meets the GenericCoreDonorLower local tangent rank/high incoming coefficient/distant eval opens. Their pullbacks to the duplicate-label parameter product are nonempty by the established class distance≥3 and target invisibility; finitely many all meet for each actual shape, irrespective of the number of words. For each high choose its full independent kernel probe set on these actual incoming movers (size exactly K_high), and for each low choose its desired distant evals (size exactly its positive conormal dimension). The class source privacy proven in §4 ensures no moved owner appears in another selected high word relation, donors immobile. Apply the literal analytic first- or second-order correction combinations of HigherWordDonorTransfer: chosen relation dual to incoming coefficient, cancel proper intermediate terms by the corresponding constant true donor columns, divide by ε or ε². Their limit projections to each low quotient are independent, total all central low-cokernel dimensions. Together with central pivots this gives a real physical full rank witness at the exact perfect r in §1 by finite nonzero ε.

For genuine higher-order use choose s≤Q, which ensures t−1−H1≥Q−1>0, so there are actual distance-two targets requiring the donor method in this specific construction (no claim other constructions cannot solve these formats). The equality of central kernel and cokernel was explicitly balanced by code coset leaders, not assumed. All other ordinary ranks now follow by deleting whole full tangent blocks below r and adding marks above r. This is a true infinite perfect theorem with arbitrary minimum and arbitrarily many actual factors, requiring only explicit (Cap) for additional passive dimensions. It is not merely a finite rank check or prior near-balanced classification. The core perhaps lies in some other known scope; no claim of literature priority or disjointness from all earlier families is made.

Remaining: arbitrary nonperfect ranks and arbitrary dimensions not satisfying this code/density/owner-slot construction. No general AOP or Lean claim.

## Exact finite syndrome-level capacity arithmetic replay
Python 3 exit 0, 720 prime alphabet instances Q=5..43, all s=5..Q+1 and several passive H0 values, checks perfect density, elementary core bound, high-flow total, and OWNER SLOT load per syndrome. It does not enumerate full codeword tuples or compute any tensor ranks over a finite field; the proof uses characteristic-zero actual rank-opens. The prime-power statement uses the same finite-field label argument. Script SHA256 613b20763840cfde88acc31de6f1ed097763362b17e9e4edf5a2171db85c7551.

```python
#!/usr/bin/env python3
"""Exact syndrome-level owner role budgets (prime alphabet instances).
No full codeword enumeration, tensor rank computation or field-rank claim.
"""
from collections import Counter
from math import isqrt
def add(x,y,Q):return ((x[0]+y[0])%Q,(x[1]+y[1])%Q)
def mul(a,x,Q):return (a*x[0]%Q,a*x[1]%Q)
def test(Q,s,H0):
    # column directions h1,h2 and remaining slopes
    h=[(1,0),(0,1)]+[(1,j) for j in range(1,s-1)]
    assert len(h)==s
    t=Q*Q;a=2*t+1;b=2*t-1;L=a+b-2;H1=s*(Q-1);H=H1+H0;g=L+H
    r0=a*b-4*t;c=(t-1)*g;D0=L+c;N0=a*b*c
    assert t*N0==(t*r0+1)*(D0+H)
    assert r0+1<=min(c,a*b-L)
    if (Q+2)*g-1>r0:return False
    sing={}
    for j,x in enumerate(h):
        for al in range(1,Q):
            z=mul(al,x,Q);assert z not in sing
            sing[z]=(j,al)
    load=Counter();g_flow=0
    for x in [(i,j) for i in range(Q) for j in range(Q) if (i,j)!=(0,0)]:
        if x in sing:
            j,al=sing[x]
            load[mul(al,h[(j+1)%s],Q)]+=g-1
            g_flow+=g-1
        else:
            al,be=x;assert al and be
            load[mul(al,h[2],Q)]+=g
            load[add(mul(al,h[0],Q),mul(be,h[3],Q),Q)]+=g
            load[add(mul(be,h[1],Q),mul(al,h[4],Q),Q)]+=g
            g_flow+=g
    assert g_flow==D0+H0-g
    assert max(load.values())<=(Q+2)*g-1<=r0
    return True
n=0
for Q in range(5,44):
    if any(Q%d==0 for d in range(2,isqrt(Q)+1)):continue
    for s in range(5,Q+2):
        for H0 in [0,2,10]:
            n+=int(test(Q,s,H0))
print(f"PASS {n} prime alphabet syndrome capacity/density cases, no rank inferred from field labels")
```

```
613b20763840cfde88acc31de6f1ed097763362b17e9e4edf5a2171db85c7551  -
PASS 720 prime alphabet syndrome capacity/density cases, no rank inferred from field labels
```
