# Full moving-central local rank for even numerator shift: true triple joint packet packing

30 December 2026 JST. PAPER theorem, no Lean. Complements audited odd-s/even-t moving theorem; covers even positive s for arbitrary m (including previously missing even m) under an explicit K progression. No nonperfect exterior or all-slope/global all-rank claim.

Take

    m≥2, s=2u≥2 EVEN, m1=m+s,
    t≥2 EVEN, a=m+t+2,
    K≥5, K≡1 (mod4), K≥s+1,
    k=2m1 K, p=mk+k/2+s,
    e=m1(K−1), e0=k/2−s,
    h_bad=s t, H=K+s,
    qstar=(K−1)/2, q_B=qstar+u−1,
    J=(2m+1)m1, p=J K+s.

Require

    q_B positive multiple of 3,   c=q_B/3,
    d=h_bad/2 ≤ c+1,
    H≤e+1≤k,
    R_own=k−s(m1+t)>0,  k≥6s,
    C≥p, N=C−p≥3k, k divides N e0.

For fixed m,s,t sufficiently large K in a progression K≡1 mod4 with q_B≡0 mod3 exists (qstar even cycles modulo3), satisfies these size gates. Then for EVERY q_ext≥0 actual generic mixed local rank is min(a k C,p(a+k+C−2)+k q_ext), with p true own full tangents and q_ext actual extra simple AC radials times the middle. This is a full local family with central proportional remainder and unbounded denominator.

## 1. Exact own base and joint packet dimensions

Actual initial own per-column E=t(k−1)+e, 0<e<k−1. Since t even and s t<k by R_own gate, full-cycle count F=mt+t/2, underadvance count p t mod k=s t=h_bad. Audited common advance schedule applies m≥2; all complete owners share A_t, all underadvanced share A_(t−1). Every full event contributes k(k−1) independent rows.

Complete count p−h_bad=JK+s−h_bad. Select J−1 perfect K-owner supports, each genuine qstar probes/full rank by audited (odd K) nearinteger isolated 3-core theorem, K e=qstar k. Joint remaining H=K+s columns include all h_bad underadvanced and H−h_bad complete. Note H=2q_B+3=3(2c+1), thus integer #triples 2c+1. h_bad=2d, d≤c+1 ⇒ enough complete owners to put every underadvanced pair in a triple with one complete (indeed H−h_bad≥d). Others all-complete triples.

Use previous exact nested common A_1/A_2 style reduction at A/A_(t−1), dim m+3: k−H virtual labels, m−1 row kills by k−1 radials each, remaining r'=ρ+m−1 e4⊗W, name e3=A_t/A_(t−1), original/virtual x_i 3-core span(e1,e2,e4). True B residual e per all H owners; true C offdiag scalars k−1 per underadvanced only. Then h_bad−1 actual e3 probes supported on underadvanced and one mixed A=e3+e4 solve all C and give h_bad selected-only constant B constraints, as audited. C-stage rank before selected constraints k(h_bad−1)+(k−h_bad).

## 2. Literal triple classes, exact lower B base

Choose q=q_B pure e2 probes with common actual C weights U q×H, selected Q rows a_i coordinate e_i^*, g_i equal within each triple, distinct nonzero across triples, t_i distinct. Triple classes precisely d mixed with two underadvanced+one complete, and 2c+1−d all-complete classes. No all-underadvanced triple.

At each selected coefficient coordinate l in its triple Γ, the q selected pure rows plus ONE actual virtual row a_j=e_l^*,g_j=gΓ,t_j distinct kill all complementary H−3=2q owner variables: square two-block Cauchy stack rank q2, generic U (partition support witness etc). Three-class residual variables at coordinate l are exactly the two other owners of same triple. If l is underadvanced, its extra constant mixed row u0 (supported on underadvanced only, all nonzero) kills the one other underadvanced variable and leaves the complete mate. If l is complete, no extra selected row and both mates remain. Thus all selected pure+extra rows independent, extra rows truly literal.

For each unselected coefficient direction l>H, assign a full triple Γ, and use TWO actual virtual Cauchy rows a_j=e_l^*,g_j=gΓ, legal t. They kill complementary 2q, leaving all 3 same-class owners. All rank conditions nonempty in SAME generic U and u0 (plus C null solve), no arbitrary row replacements. Base additional virtual rows H+2 E0, E0=e+1−H≥0; every such row q independent, including prefixes. At base residual direct variables:
- all-complete class Γ: each of its 3 owners has two selected-mate coordinates plus MΓ assigned unselected, demand MΓ+2;
- mixed Γ: its two underadvanced owners have only the one complete-mate selected coord plus MΓ, demand MΓ+1; its complete owner has both underadvanced selected coordinates plus MΓ, demand MΓ+2.
These are exact coordinate scalar variables, no hidden equations or coupled mixed constant lines, precisely because two-under triples leave a single under variable in each mixed selected constraint (killed). Total base residual count 3 Σ_Gamma tΓ+d with tΓ=MΓ+2 for pure, MΓ+1 for mixed.

## 3. Exact residual triple activation, including leftover singleton transfer

Assign the E0 unselected coordinates to balance min-demands tΓ between triples: first fill mixed classes of baseline1 toward2, then cyclic allocation. These integer tΓ differ by at most1, all≥1. Let L=Σ tΓ. A full activation row chooses c=q/3 distinct classes; its actual coefficient row a_j is arbitrary on the disjoint selected+assigned coordinate pools of those classes, zero others, g_j distinct all classes and new t_j. U columns of their 3c=q distinct owners form invertible square, scaled Loewner factors nonzero. Hence these q equations are equivalent to one scalar evaluation per active owner. For each class, choose its assigned activation coefficient arrays generically; for pure class tΓ rows kill all each owner's tΓ variables, and for mixed class tΓ rows kill both underadvanced owners and leave exactly one line of variables for its complete owner. Every prefix of these rows is independent on all active owners (coordinate-suppression of a few selected columns does not affect generic arbitrary coefficients on each owner's remaining coordinates). Finite rank opens across owners of same class in the SAME coefficient array intersect. Distinct class coordinates disjoint.

Schedule all tΓ activations with full rows and perhaps final partial row AS FOLLOWS. Let rem=L mod c and Ffull=floor(L/c). There are 2c+1 classes, of which d mixed and 2c+1−d pure. Since d≤c+1, at least c pure classes; choose rem DISTINCT pure classes (if rem>0) to reserve their last activation for final partial row. All tΓ≥1 so this is possible. Remaining class degrees sum c Ffull. Their max ≤min(tΓ)+1≤2 min(tΓ)≤Ffull (since L≥(2c+1) min(tΓ)). Schedule them into Ffull rows of c distinct classes by concatenating each class repeated its degree, assigning consecutive positions modulo Ffull (no repeat of a given class in one row since degree≤Ffull; every row c entries). Thus ALL mixed classes finish before final partial row. Every full row rank q.

After these full rows precisely one scalar line remains in each mixed class (in its complete owner) and, if rem>0, three one-dimensional owner lines in each of the rem partially finished pure classes. The residual pool coordinates of distinct classes disjoint. If rem>0, use ONE mixed final virtual row:
- activate each of those rem pure classes once more, choosing its coefficient vector nonzero on each of the three remaining owner lines (finite generic open inside its pool), giving 3 rem active owner columns;
- simultaneously choose min(d,q−3rem) distinct completed mixed classes, using coefficient vector nonzero on the one remaining complete-owner line in each, with other two owners already zero.
All coefficients independently choosable in disjoint class pools. The active owners are distinct (pure vs mixed classes) and number ≤q. Full-spark U with nonzero Loewner factors gives exactly one independent equation per active scalar. Hence this row fills q unless all residual already saturated. Remaining completed mixed singleton scalar lines then group in batches q distinct owners per extra virtual row, same argument; last partial saturates. If rem=0 start directly with these singleton batches.

The exact number of final virtual rows needed is ceil((3L+d)/q); every row independent q until possible final partial, and true physical coefficients chosen as stated. This is a genuine cross-class correction: the partial-class row slack is actually filled by scalar outputs from other mixed classes, not adding separate rounded ranks. No arbitrary independent subspace placement.

Use any prefix if available k−H virtual rows stop early in base or final schedule, or extend after saturation. Selected q H rows plus h_bad true constant extra rows independent; each base/activation adds q rows until last saturation. Thus B total rank equals min(H e,q_B k+h_bad). Actual Q full column rank/nonzero open intersects the nonzero maximal coefficient determinant in free virtual a_j at fixed selected coordinate rows, as in all preceding packet proofs. True lower rank uses R_own=H e−q_B k−h_bad=k−s m1−s t>0 by gate, so combined C elimination adds exact k(q_B+h_bad) independent rows.

## 4. Exact upper own and perfect exterior

Upper q_B+1=qstar+u pure B probes suffice by partitioning H B-variable support into perfect K and remaining s. K e=qstar k; s e/k=u−s/(2K)<u. Nearinteger odd-K all-q packet theorem gives full s support with u probes (u≤qstar by K≥s+1). Common actual reduced B geometry rank opens intersect across supports, rank all H B variables; earlier C/mixed solve gives zero C. Thus joint upper at q_B+h_bad+1 full.

Total own residual p e+h_bad(k−1)= (J qstar+u−1+h_bad)k+R_own, so true own lower independent and upper full differ by one (perfect J−1 K plus joint). All original common physical rank opens and separate correction supports intersect as previously audited.

Exterior central theorem applies a−m=t+2≥4,N≥3k,e0/k=1/2−s/k in [1/3,2/3]. Its w=t+1 per-unowned independent annihilator probes and perfect additional count N e0/k give exact exterior rank, support only unowned columns; generic physical opens meet preceding own ones. Thus base q_base=(k−1)F+N(t+1), exact adjacent total counts

    q_low=q_base+(J−1)qstar+q_B+h_bad+N e0/k,
    q_high=q_low+1.

True independent/full, smaller q_ext by subset, larger by extension. Full expected local rank for every q_ext. Uniform splitting k|b gives global rank at r=(b/k)p, denominator unbounded (gcd(k,p) divides2s). Other K progressions/nonperfect exterior/odd t not established by this theorem.
