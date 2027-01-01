# Mixed-alphabet abelian-code transfer with colored physical donor spares

PAPER theorem. Extends the independently audited arbitrary higher-order signed q-ary code construction, not a recheck of its old prime-alphabet witnesses. The new geometry works for general finite abelian label groups and heterogeneous actual factor sizes. The code arithmetic is only for indexing physical coordinate words; ALL actual Segre tangent ranks and rank-open arguments are over C. No characteristic-change argument, Lean completion or H3 changes.

## 1. General mixed-alphabet label and core gates

Let Y be ANY actual Segre core with vector ambient dimension N0 and affine tangent dimension D0. Append s actual physical factors, with coordinate-label finite abelian groups A_j of orders q_j≥2. Write P=∏q_j and H=Σ(q_j−1). Let m≥2 be an integer. For the first m factors write A_i=B_i, with n_i=|B_i|, and syndrome group G=∏_(i=1)^m B_i, τ=∏n_i. The first m syndrome homomorphisms φ_i are the standard single-coordinate embeddings. For j>m suppose we have injective homomorphisms φ_j:A_j→G such that every two distinct images meet only in zero. Thus nonzero elements of any extra image have support on at least TWO basis coordinates (otherwise they lie in a first-m image). The kernel
    C={w∈∏A_j: Σ_j φ_j(w_j)=0}
has size M=P/τ since the first m embeddings make the sum map onto. The nonzero words of C have Hamming distance at least3 from zero, since singletons are injective and no sum of two nonzero entries on distinct axes can be zero. Hence C has minimum Hamming distance≥3. There are exactly H distinct singleton nonzero syndromes.

Let ℓ be the smallest integer with 2^ℓ≥m+1, and Ksp=2^ℓ. Assume s≥m+1+Ksp. Reserve physical axis m+1 for nonsingle movers and Ksp DISTINCT physical spare axes beyond it, one for each color in (Z/2)^ℓ. Each spare alphabet has some fixed nonzero element. For each basis i suppose there is an injection from B_i\{0} into A_(m+1)\{0}; for each singleton axis j assume a designated different physical axis l(j) with an injection A_j\{0}→A_l(j)\{0}. These are only injections of nonzero LABELS, not required to be homomorphisms. In particular the size inequalities suffice. Define the integer slot bound
    Bsing=s,
    Bmove=Σ_(i=1)^m ∏_(h=i+1)^m n_h,
    Bdonor=∏_(i=1)^m(n_i+1)−τ−1,
    Bcap=Bsing+Bmove+Bdonor.
Empty product=1.

For a proposed uniform base own count r0≥1 assume the genuine independent-core premise: actual ordinary full Y tangents are independent at each of r0,r0+1,r0+2. (This can use any accepted exact lower theorem on the ACTUAL core, not a conjectural generic rank, and not an auxiliary rank.) Set
    D=D0+H, g=N0−r0 D, e=τg−D, ε=|e|.
Assume the exact scalar gates
    g≥2, g−1≥M ε, D>M ε,
    r0≥Bcap g+(2^m−1) ε M².
Then ALL ordinary secant dimensions of the full physical product are expected. For e≠0 the actual adjacent critical ranks are R−1,R if e<0 and R,R+1 if e>0, with R=P r0+M. For e=0 the actual perfect rank R is both independent and spanning. This is a theorem within the stated gates; no claim those gates apply to every ambient, arbitrary core or aspect ratio.

Indeed r*=P N0/D=R+M e/D, so the rounding statements are exact. Put r0+1 owners at each codeword (high) and r0 elsewhere (low). By the established generic independent-core local probe theorem the exact central gap at a word is N0−D0 r_w−Σ_neighbor r_v, actual local rank is min(N0,D0 r_w+Σ_neighbor r_v), and the selected incoming radial relation-coefficient maps on highs and distant pure radial evaluations on lows have the full required rank on common actual opens under separated equal-label classes. The code min3 property gives baseline high actual kernel d=D0−g, every singleton neighboring low gap g−1 and every other low gap g. We now give the ACTUAL flows, donor classes and slot proof before applying that geometric theorem.

## 2. Leader offsets, color-compressed donors and exact simultaneous physical realizability

For any nonzero syndrome use its unique singleton leader if it lies in a nonzero φ_j image. Otherwise use the canonical vector on the first m axes given by its actual coordinates in G, of support J⊂[m] with |J|≥2. Subtracting that leader gives its unique assigned high codeword. A high's assigned lows comprise one for every nonzero syndrome, with H singleton neighbors (none of these neighbors is shared by any other high) and τ−1−H nonsingle lows (no neighboring high).

A singleton flow from high w to target w+x e_j uses one source mover owner at w+f_j(x)e_l(j), with f_j the specified nonzero injection, and has no donor. Mover is distance1 from w and distance2 from target; its actual off-axis arm in direction l(j) is the selected incoming radial to w. For a nonsingle flow with target v=w+Σ_(j∈J)x_j e_j, use mover at w+f_i(x_i)e_(m+1), where i is the first index of J and f_i is the specified basis nonzero injection. Choose m distinct nonzero elements u_i in (Z/2)^ℓ and color each subset S⊆[m] by χ(S)=Σ_(i∈S)u_i. If S≠T and |S△T|=1 or2 then χ(S)≠χ(T). For each nonempty proper S⊊J choose an immobile donor at the actual word
    w+Σ_(j∈S)x_j e_j + η_(χ(S)) e_spare(χ(S)),
where η is the fixed nonzero label in that spare physical axis. It has the EXACT SAME actual core label as the mover. These are distinct owner slots; no coordinates or factors are fused. Each flow uses at most 2^m−1 slots including mover.

All duplicated class members have actual pairwise distance≥3: mover to donor differs in |S|+2 axes; if two donors have distinct colors, they differ in ≥1 basis axis and both distinct spare axes; if colors coincide, |S△T|≥3 basis axes differ. Every donor is distant (≥2) from target since at least one missing J coordinate and its spare differ, and mover is also distant. Every mover is private to its source high, since every other high is distance≥3 from source. The same statements hold for ANY nonsingle target reached by a nonzero vector in the first m axes, not only canonical assignment. This is why compressed colors do not introduce any spurious derivative terms or collisions.

To recall the precise actual higher-order donor mechanism being consumed: after fixing the separated class labels on the common actual rank-open, choose the central high relation coefficient vectors dual to the designated incoming mover-arm coordinates. Move the designated physical owner in each of the J actual factor directions by the same parameter t, using the literal coordinate basis line. Its selected incoming off-axis arm has expansion on w+Σ_(j∈S)x_j e_j with coefficient t^|S| times its fixed pure core tensor for every S⊆J. Each proper nonempty term is canceled EXACTLY by the literal immobile matching donor off-spare arm at the corresponding intermediate word. Those columns exist in the true full tangent, and the duplicate core is literal. Source privacy and the dual coefficient choice exclude any other moving arms in this chosen relation, and donors do not move. After the cancellations and division by t^|J|, its target projection is exactly the assigned pure probe. Thus the general higher-order donor theorem's central pivot plus probe lower bound applies. The proof uses genuine polynomial curves and independent projected minors, not an abstract matching alone. The equal-core restrictions do not destroy local rank opens: each duplicate class meets any closed word-neighborhood at most once and is absent from its own target neighborhood. Having allocated distinct classes with no shared owner slot, every relevant local variable projection is onto the independently variable physical-core tuple. Hence the finite rank-open conditions intersect on the irreducible common class parameter space as in GenericCoreDonorLower.

## 3. Uniform exact slot allocation on mixed products

Consider baseline flow sending g−1 units to each assigned singleton target and g to every assigned nonsingle target, from every code high. Its assigned demand per high is
    F=H(g−1)+(τ−1−H)g=(τ−1)g−H,
and true central kernel d=D0−g=F−e. This baseline is just a role-count reference, not assumed to solve the nonperfect sign cases yet.

For each fixed role offset, translating across the code highs traverses its syndrome coset exactly once (the full word space is a finite abelian group). Hence for a given physical word one counts role offsets of its syndrome. For singleton movers, at most one coefficient x for each original j can yield that syndrome, by injectivity of f_j and φ_l(j). Thus there are at most s such offsets. A nonsingle mover offset fixes its injected first nonzero coefficient, if one exists; for each possible first nonzero index i, there are at most ∏_(h>i)n_h full syndromes with this value. For an individual nonempty proper subset S⊊[m], the donor's fixed spare/color offset is known; the given word syndrome minus this offset determines all its basis values on S, because their standard-coordinate embeddings are independent in the DIRECT PRODUCT G. Consequently at most ∏_(i∉S)n_i target syndromes contribute this donor role. Summing over all proper nonempty subsets yields exactly Bdonor, regardless of sharing spare axes by color. Summing singleton, nonsingle mover and donor bounds gives maximum baseline role count ≤Bcap g at every physical word. Every role has a distinct allocated owner slot. No need to enumerate C or the enormous set of owner tuples; this is a uniform bound even when alphabet sizes vary arbitrarily within the stated gates.

## 4. Code tree and signed rank repair

For each j>m and nonzero x∈A_j, let g_j(x) be the word with x in axis j and the additive negatives of its syndrome φ_j(x) on the first m axes. These words are in C. Their additive spans are all of C: an element of C is determined uniquely by its extra coordinates, as its first m coordinates must be their negative syndrome sum. The Cayley graph using these generators is connected. Each generator has 2..m nonzero basis components plus the single extra component j, because distinct image subgroups intersect only at zero. Choose any spanning tree on the M highs, root u. Along an edge with parent p and child h=p+g_j(x), the former singleton target p+x e_j belonging uniquely to p is accessible from child h by the actual 2..m basis-coordinate differences φ_j(x); conversely the singleton h−x e_j belonging uniquely to h is reachable from parent p by the negatives of these same basis-coordinate differences. Both fit the actual nonsingle donor construction above, using the SAME physical core/donor conventions and private sources.

For each nonroot vertex h let a_h count its subtree vertices and f_h=ε a_h. Then Σ_edge f_h≤ε M²; Σ_children f_child=f_h−ε at nonroot; at root sum is (M−1)ε. Any assigned singleton demand reduced or replaced by those edge flows needs at most Mε total, since only edges incident to its unique assigned high can affect that singleton. Thus g−1≥Mε suffices for every reduction/insertion below. Every extra tree-flow unit uses ≤2^m−1 actual role slots. The overall per-word slot demand, even if ALL additional slots fell in one word, is ≤Bcap g+(2^m−1)ε M²≤r0, so distinct labels/slots at every actual population ≥r0 are available after correction. Removed baseline flow units only free slots.

If e=0, d=F and baseline entirely repairs both signs, giving rank R independent and spanning.

If e=−ε<0: at true upper R baseline highs each have d=F+ε actual kernel, all their old target demands F filled by baseline. So the true ambient is spanned. At true lower R−1 downgrade ONLY root from r0+1 to r0. It is now a low with gap g, formerly root-singletons have gap g rather than g−1, no other low gap changes, and every remaining high still has d=F+ε. (This follows from min3 and unique neighboring high.) Keep baseline supplies of remaining highs; for every parent p and child h send f_h from h to the parent's unique associated singleton p+x e_j. If p is nonroot remove the same amount from p's baseline at this target; if p is root there was no remaining baseline supply and its old singleton has free gap g. Then every nonroot high sends exactly F−Σ_children f_child+f_h=F+ε=d, every low stays within its true capacity, and high-source privacy is maintained on the subset of C. So ALL true high relation directions are repaired and the lower tuple is independent.

If e=+ε>0: at true lower R, each baseline high kernel dim d=F−ε. Remove ε from one of its assigned singleton target allocations, giving exactly all its true relation directions independent target probes. At true upper R+1 upgrade ONLY root from r0+1 to r0+2, with genuine core independence at this count by hypothesis. Its own true kernel rises by D0, every other high remains d, root's singleton gaps become g−2 and its others stay g, with no other low changes. This leaves root assigned demand F−H. Use that adjusted baseline, but reverse every tree edge correction: send f_h from parent p to child's singleton h−x e_j, replacing the same amount of the child's baseline. Each nonroot high sends exactly F−f_h+Σ_children f_child=F−ε=d. Root sends F−H+(M−1)ε≤F−ε+D0 because D>Mε. All genuine low demands are filled; high-source privacy still holds. Every low gap is nonnegative (g−1≥Mε with M≥2). The actual upper spans. In both signs F−ε>0 follows already from H≤τ−1, g−1≥Mε and τ≥3. The actual lower and upper rank conclusions follow from the physical donor construction, the slot bound, and independent-core rank opens in §2, not just from flow arithmetic. Finally adding actual marks to a full-span tuple and deleting actual independent blocks extend both critical certificates to every ordinary rank. This proves the abstract theorem.

## 5. Explicit unequal cyclic alphabet systems, including arbitrary composite dimensions

Take m≥4, n_i≥4m, let N=max_i n_i occur at least twice. The first m basis groups are B_i=Z/n_i. Choose
    m+1+2^ceil(log2(m+1)) ≤ s ≤ 2^m−1.
For j>m choose pairwise distinct supports I_j⊂[m] of size≥2 (there are 2^m−1−m available). Require q_j≥2 to divide every n_i for i∈I_j. Put q_(m+1)=N and choose I_(m+1) on maximum-size basis axes, possible since at least two occur. For every extra define the explicit homomorphism
    φ_j(x)_i=(n_i/q_j)x mod n_i  if i∈I_j;
              0                         otherwise,
with x∈Z/q_j. A nonzero x gives a NONZERO coordinate in each i∈I_j: n_i divides (n_i/q_j)x iff q_j divides x. Thus any nonzero image element has support exactly I_j even for COMPOSITE q_j,n_i. Distinct supports imply pairwise trivial intersection among these extra image subgroups and with any single-coordinate basis image. Each map is injective. No prime-power, coprimality or equal-size assumption is needed here. All q_j≤N. Nonzero first-coordinate values inject into the size-N mover group A_(m+1), and each singleton coefficient injects into an off-axis size-N basis group by choosing between the two max-size axes. Ordinary label integer injections suffice. Choose any Ksp reserved axes after m+1 as color spares (all have q_j≥2). This explicitly realizes all abstract coding hypotheses for mixed cyclic physical factor sizes.

Moreover with n_min≥4m and m≥4,
    Bdonor/τ=∏(1+1/n_i)−1−1/τ ≤ 1/3
by binomial(m,t)≤m^t and geometric sum from t≥1 at m/n_min≤1/4;
    Bmove/τ=Σ_(i=1)^m 1/(n_1···n_i) ≤1/(n_min−1)≤1/15;
    Bsing/τ≤2^m/n_min^m≤(1/8)^m≤1/4096.
Hence Bcap≤τ/2. This is an exact uniform gate including unequal basis sizes and mixed alphabet spares.

## 6. Unconditional arbitrary-composite mixed-list family

For any cyclic mixed system of §5 choose ANY signed integer e, ε=|e|, and any integer z≥Mε+2. Define three genuine core dimensions
    a=τz+1,
    b=τ² z²+τ z(H−1)−z−e,
    L=a+b−2, E=L+H,
    r0=ab−E, c=r0+z.
Core ambient N0=abc and affine tangent D0=L+c. The full actual format consists of these three core axes AND all s original heterogeneous additional axes. As in the signed code arithmetic (not a new rank replay),
    ab=z(τE−1)−e,
    N0−r0(D0+H)=Ez=g,
    D=D0+H=ab+z=τg−e.
Since E≥τz, z≥2 and z≥Mε+2, we have g≥2, g−1≥Mε and D>Mε. Explicitly b≥τ²z²−2z is positive, so E≥τz. Also r0=(τz−1)E−z−e>0 and
    r0−Bcap g=((τ−Bcap)z−1)E−z−e
             ≥τ²z²/3−2z
             ≥(2^m−1)z² ≥(2^m−1)ε M².
For the first bound use Bcap≤τ/2, τz≥6, E≥τz, z≥ε+1. For the second use τ≥16^m, m≥4. The third uses z≥Mε and ε≥1 or ε=0. Thus the full exact slot gate follows. No numerical tests substitute these symbolic bounds.

All core counts r0,r0+1,r0+2 satisfy p≤c and p≤ab−L because z≥2 and E=L+H with H≥2. They have actual independent core tangents: choose p distinct last-coordinate C owners; in each C slice the p pure AB vectors from C arms are independent, and in an occupied slice the extra AB tangent adds L independent quotient directions because the other p−1 generic true pure AB radials are independent modulo the own AB tangent of dimension L+1 (p−1≤ab−L−1). These local nonempty actual opens meet, so rank exactly p(L+c). This proof uses NO previous AOP or H3 core rank claim. The abstract theorem now gives all ordinary ranks, including both genuine adjacent criticals for nonzero e or the perfect critical for zero e.

In particular any prescribed nonempty finite list of dimensions d_1,...,d_v≥2, each an ARBITRARY integer (no prime-power or common divisibility constraint on the list), can occur as actual appended axes: first choose m≥4 large enough that m+1+2^ceil(log2(m+1))+v≤2^m−1, choose any common multiple N≥4m of the d_i, set all basis axes, mover and reserved color spares to size N, and append those d_i on the remaining v distinct support axes. The support divisibility gates then hold. Such choices of m exist because 2^ceil(log2(m+1))≤2(m+1) while 2^m grows faster than any linear function of m. The minimum of the FULL format is exactly min_i d_i (N and the explicitly large core dims are no smaller). Thus any prescribed MINIMUM INTEGER dimension and any finite requested heterogeneous factor list are genuinely embedded in unconditional infinite perfect and signed nonperfect all-rank families. Factor counts can be arbitrarily large, and N can be varied through common multiples. This is an embedding/realization theorem, NOT closure for an arbitrary given dimension tuple without the constructed extra axes or core. For general preassigned cores §1 requires actual lower independence plus the exact gap/slot conditions; no universal dispatcher is asserted.

## 7. Exact arithmetic and label replay

The replay below checks colored donors' distance property for all subsets in the tested m range, mixed cyclic indicator image support conditions, the symbolic Bcap bounds, exact signed critical arithmetic, slot capacity and elementary core thresholds for heterogeneous composite basis sizes. It does not enumerate codewords, perform tensor computations, or rerun any older rank witness.

```python
#!/usr/bin/env python3
"""Exact mixed-alphabet cyclic parameters and colored-spare label arithmetic."""
from fractions import Fraction
from itertools import combinations
from math import prod
cases=0
for m in range(4,9):
    Ksp=1<<m.bit_length() # least power of two >=m+1
    kcodes=[i+1 for i in range(m)]
    subsets=list(range(1<<m))
    def color(mask):
        y=0
        for i,u in enumerate(kcodes):
            if mask>>i&1:y^=u
        return y
    for U,V in combinations(subsets,2):
        if (U^V).bit_count()<=2: assert color(U)!=color(V)
    assert max(map(color,subsets))<Ksp
    supports=[tuple(i for i in range(m) if mask>>i&1)
              for mask in subsets if mask.bit_count()>=2]
    assert supports[0]==(0,1)
    B0=4*m*60
    for mixed in [False,True]:
        N=6*B0
        ns=([N,N]+[B0*(1+(i%5)) for i in range(2,m)]) if mixed else [N]*m
        assert min(ns)>=4*m and ns.count(N)>=2
        tau=prod(ns)
        for s in [m+1+Ksp,2**m-1]:
            I=supports[:s-m]
            assert len(set(I))==s-m and all(len(u)>=2 for u in I)
            qextras=[N]+[[4,6,10,15,30][i%5] for i in range(s-m-1)]
            for q,J in zip(qextras,I):
                assert all(ns[i]%q==0 for i in J)
                for t in {1,q//2,q-1}:
                    assert 1<=t<q
                    assert all((ns[i]//q*t)%ns[i]!=0 for i in J)
            qs=ns+qextras;H=sum(q-1 for q in qs);P=prod(qs);M=P//tau
            assert H<tau and P==M*tau
            Bdonor=prod(n+1 for n in ns)-tau-1
            Bmove=sum(prod(ns[i+1:]) for i in range(m))
            Bcap=Bdonor+Bmove+s
            assert Fraction(Bdonor,tau)<=Fraction(1,3)
            assert Fraction(Bmove,tau)<=Fraction(1,15)
            assert 2*Bcap<=tau
            for e in [-15,-1,0,1,15]:
                eps=abs(e);z=M*eps+2
                a=tau*z+1;b=tau*tau*z*z+tau*z*(H-1)-z-e
                L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
                N0=a*b*c;D0=L+c;D=D0+H;g=E*z
                assert min(a,b,c)>=min(qs) and r0>=1 and r0+2<=min(c,a*b-L)
                assert N0-r0*D==g and tau*g-D==e
                assert g>=2 and g-1>=M*eps and D>M*eps
                assert r0>=Bcap*g+(2**m-1)*eps*M*M
                R=P*r0+M;star=Fraction(P*N0,D)
                assert star==R+Fraction(M*e,D)
                F=(tau-1)*g-H;d=F-e
                assert d==D0-g and d>0
                if e<0: assert R-1<star<R and d==F+eps
                elif e>0: assert R<star<R+1 and F-H+(M-1)*eps<=d+D0
                else: assert star==R and d==F
                cases+=1
print(f"PASS: {cases} mixed composite signed/perfect parameter cases, subset coloring m=4..8; no codeword or tensor enumeration")
```

```
fd2c9e5463ac4ce1cc30ab3c5a8b8a2764be8ae16aad14a760174323b6887d87  -
PASS: 100 mixed composite signed/perfect parameter cases, subset coloring m=4..8; no codeword or tensor enumeration
```
