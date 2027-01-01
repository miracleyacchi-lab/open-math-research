# All a≥3 local baseline compounds: nonbinary active-axis allowance and exact a=4 three-path correction

2027-01-01. Actual characteristic-zero supplement to fixed source SHA 4ef6ad9569bde4972dccfa87efd52747d23dd20a3cd6f9e30be15655c7667e15 (a=3 or a≥5 binary centers) and central lemma SHA a418b4c6da939e18150488692fe9012923a253ca029f594ebffa3a4cb5be80fd. This does NOT claim the central a=4 normal-line frame; rather it uses a different central quotient with two-dimensional conormals and kills exactly three literal compatibility obstructions by actual sparse path relations. The all-C consumer is still restricted to s|q. 

## 1. Extended exact guards and result

Any a≥3 chosen ACTUAL core factors (not necessarily binary), use two independent basis vectors in each as the center subcube. Let c=sum over these a factors of (dim−2). Core P,G as before, q≥2, 1≤s<q, G=(a−1)q+s, H=aq+s, n=P−H. Require
    c≤s−1.
For all a except4 set delta=1, q0=q−1 and use parent central frame. For a4 set delta=2, q0=q−2≥0 and use new central construction below. Then b=G−a noncenter PROJECTIVE ARM directions including extra coordinates of active center factors, and
    b−(a−1)q0 = s−a+(a−1)delta =
        s−1  (delta1), or s+2 (a4,delta2).
Call this number |K|. Sparse graph helpers r=(a−1)b−q0. For m≤floor(q/s), require enough actual NON-ACTIVE offset factors for m+1 binary codewords distance≥5 including zero, and n≥m[2^a+17r]+1 (as parent, adjusted q0). 

Then same actual one-extra prototype: m true groups of a ordinary labels, each conormal sum dimension aq=H−s; true extra rank sm on their s-dimensional quotient sum. For s|q and full m=q/s guards, all-C exact ordinary+last-axis-only marked rank min(PC,Cn+tG). Ordinary fixed count n exact every C; lower adjacent n−1 at C*=floor(nG/H) needs separate exact theorem and C*≥q as parent. This now includes actual a4 and active factors of dimensions>2 when c≤s−1. Not arbitrary active dims, other residues or whole AOP.

## 2. Expanded actual tangent support and common-K relations

Choose full actual coordinate basis in each active factor with labels 0,1 designated binary subspace, and any alternate labels indexed t≥2. Centers p_i actual binary singleton words as parent (all other factors baseline). Their true affine tangent union Tsum basis:
- base v, a binary singleton centers p_i, e=binom(a,2) binary center edges eij;
- E_{ik}, one genuine original factor arm of owner i for each of b=G−a projective extra coordinate directions k. If k belongs to active factor r with alternate label t≥2, then E_{r,k} is SINGLE actual alternate label t in r (replace active center's factor); for i≠r E_{i,k} is double word flipping binary center i and alternate t in r. If k belongs to any outside factor, all E_{i,k} are double words as parent.
These are distinct actual coordinate words; Tsum dimension 1+a+e+ab; each T_i consists of its center p_i, v, a−1 incident edges and its b extra arms. No fusing nonbinary factors.

Partition b directions into J_i of size q0 for i=2..a and remaining K of size above. Place ALL c alternate active-factor directions in K; possible by c≤s−1≤|K|. Thus all private J_i consist of axes outside active a. For a4 reserve additionally three distinct k∈K from outside active factors (possible because |K|=s+2 and c≤s−1). They will use path relations below; all others star relations. 

Use same Ψ map on noncenter owner arm rows, with M1=0,M_i coordinate extraction J_i. For q0=0 this is simply Σ w_i onto C^b (private row types none). Sparse kernel basis types2,3 same proof and actual pure realization as parent (all private arms in outside actual factors, no alternate active-factor leakage). For each common k∈K choose star tree root r (all others i):
- if k outside active factors, r=1 unless selected special a4 path;
- if k alternate label in active factor r, choose that very r as root.
Actual pair relation (e_r−e_j)⊗e_k realized if active alternate k∈r by pure label with actual vector at factor r equal basis0+basis1+basis_t, at j basis0−basis1, all other factors baseline. Its six support cells are exactly
    v,p_r,E_{r,k}, −p_j,−e_{rj},−E_{j,k}
(with sign irrelevant for named radial p_i), so after centers killed relation exactly v−e_rj+E_{r,k}−E_{j,k}. No extra E_{u,k} leakage or additional helper coordinates. Thus E_{r,k} literal common projected tangent rep via v and incident shared edge e_rj, as previous root1 case. All active alternate arms stay in common K, so no private relation uses their ambiguous owner-center amplitudes. All other sparse relations and outside helper labels as previous, support ≤16 and offsets vary ≤2; active alternate arms do not change any non-active offset coordinate. For a4 path directions all outside active factors, so their relation realization unchanged. Per-k star/path vectors form a basis of zero-sum row relations; type2/3 independence by private diagonal slots unchanged. 
Total genuine initial graph relations r=(a−1)b−q0, exact span as before. For every a≠4 use central W_c dimension a+1, center U_i dim a, common v. Projection to Ψ quotient common dimension |K|=s−1, all K star reps literal, so true projected common dimension s. This proves parent result with nonbinary active factors under c guard (remaining packing and extra eval unchanged). 

## 3. New central geometry for a4, delta=2 (NOT old normal-line claim)

In the 4 actual designated binary-center subspaces S_c contains coordinate words of weight≥3, the four centers, and only ONE additional actual pure mark x=(1,1,1,1). Its projected vector is v+Σ_{edges ij}eij (centers removed). Six edges, W_c dimension6=a+2. Each selected central tangent width4: true normal N_i^c has v coefficient0, edge support solely the opposite triangle (edges avoiding i), and sum of these three coefficients zero. Thus dim2 as stated. Their span is the entire dimension5 edge-sumzero space E: differences of any two adjacent edge coordinate functionals lie in some opposite triangle's N_i; the line graph of complete K4 connected, so these differences span all differences and hence E. Therefore their common projected central intersection exactly line v. 

The true relation tuples
    ℛ = { (F_1,F_2,F_3,F_4): F_i∈N_i^c, Σ F_i=0 }
have dimension8−5=3. Explicit parameterization: for each unordered pair i<j define x_{ij}=F_i(e_{uv}) where {u,v}=[4]\{i,j}; then F_j(e_{uv})=−x_{ij} exactly the sum-relation equation on that edge, other F_k at endpoints vanish. The condition F_i's opposite-triangle coefficients sum0 says
    Σ_{j>i}x_{ij}−Σ_{j<i}x_{ji}=0   for every i.
Thus x12,x13,x23 free, x14=−x12−x13, x24=x12−x23, x34=x13+x23, fourth equation automatic. These three evaluations form basis of relation-dual space. All exact characteristic-zero formulas; no GF scan.

## 4. Three literal path constraints remove exactly the excess noncenter common directions

For a4 use q0=q−2 and |K|=s+2. Choose three distinct k in K outside active factors (guaranteed). Label them k_{12},k_{13},k_{23} (names unrelated to private coordinates). For each k_{ij} use a PATH spanning tree on the four center owners: begin at leaf j, end at leaf i, intermediate vertices the complementary pair u,v in any order. Thus middle edge {u,v} is complement of {i,j}. For each adjacent directed edge r→t on this path, use sparse graph relation (e_r−e_t)⊗e_k. It realizes by the exact same physical pure radial mark as parent, and projected relation
    v − e_{rt} + E_{r,k} − E_{t,k}=0 modulo actual radials.
The remaining |K|−3=s−1 common coordinates use ordinary star root as §2; type2 and3 private unchanged. Each path's three row relations independent basis of zero-sum rows, so span entire kernel Ψ and independent with all others. Actual sparse radial realization, coordinate helper budget and group label independence unchanged. 

Projection from Tsum/S_g to noncenter quotient Ψ has kernel W_c, with all graph relations independent in noncenter components. Each owner's U_i supported on central tangent four plus its b noncenter graph arms injective (w→(w,M_iw)), hence width G. Common projected tangent intersection has central kernel exactly line v. Its image under Ψ must lie in coordinate space K (dimension s+2). Need determine which K-combinations have a compatible actual common lift. Choose representative for each k as root owner's E_root,k; each owner's representative with same noncenter projection equals root plus a central shift c_{i,k}, since literal relation along tree edges gives successive
    E_{t,k} ≡ E_{r,k}+v−e_{rt}.
For linear combination with coefficients λ_k, common lift exists exactly when some central c∈W_c satisfies
    F_i(c) = Σ_k λ_k F_i(c_{i,k})   for all F_i∈N_i^c, all i.
This is solvable iff RHS annihilates every relation tuple in ℛ (ordinary finite-dimensional duality), because left map is evaluation by those actual normals. For star tree shifts c_{i,k}=v−e_root,i (nonroot), in corresponding central tangent so contribution to EVERY F_i zero. For path k_{ij}, relation tuple evaluation of shifts:
    Σ_l F_l(c_{l,k}) = − Σ_{oriented edges r→t} Σ_{l downstream} F_l(e_{rt}),
base v ignored. First edge endpoints both annihilate it, downstream includes both other leaves/intermediate vertices whose sum evaluates zero by relation; hence first term0. Last edge downstream just incident endpoint, zero. Middle edge {u,v} downstream consists incident endpoint plus final leaf i, gives exactly −F_i(e_{uv})=−x_{ij}. Thus compatibility conditions are for all relation variables
    −λ_{k12} x12 −λ_{k13} x13 −λ_{k23} x23=0.
Explicit compatibility coefficient matrix, taking the three relation tuples with (x12,x13,x23) respectively (1,0,0),(0,1,0),(0,0,1), all x_i4 determined by §3, and columns (k12,k13,k23):
    [−1, 0, 0]
    [ 0,−1, 0]
    [ 0, 0,−1].
Every additional star-K column is zero by incident-edge evaluation. The three x free ⇒ precisely λ_{k12}=λ_{k13}=λ_{k23}=0, no constraint on other K coordinates. Therefore common image dimension s−1 and common intersection dimension s−1+1=s. Its literal basis v plus the remaining s−1 star common reps E_root,k (root1 or active-arm owner r as §2), no projection-inferred invented vector. Central + noncenter quotient dimension W=6+(b+q0)=G+q=H, true individual U widths G; exact conormal sum dimension aq=H−s. All relations imposed through pure radial marks and actual coordinate helper labels from previous sparse proof; no center star weakened. 

This is the actual correction for central a4 obstruction; we do not establish a4's old delta1 normal-line frame, which remains excluded. The paths are explicit fixed orientation choices depending only on four owner indices, with actual pair products for each edge.

## 5. Same-label multiple-group one-extra prototype and consumer

For a≠4 use parent central + sparse graph local proof with alternate active common roots as §2. For a4 use §§3–4. In either case actual group radical count ≤2^a+17r (central radials at most2^a, every sparse relation max16 outside helpers; active-root relation no helpers), independent projected relation components and coordinate outside radials, with exact quotient dimension H. All group centers and helper labels actual; full support in non-active offset factors differs by at most2 from group baseline (paths only one outside arm, active-root zero offset changes, type3 at most two outside arms). Thus parent multiple-group coordinate separation by distance≥5 non-active offset label code, group supports disjoint and outside selected group's true Tsum (offset radius1) and extra star baseline0. All local pair/group intersection and extra rank-open witnesses use exact literal common s reps; extra witness ms≤q gives independent evals outside star; coordinate extension filler counts identical because H unchanged. Intersect on same irreducible full actual-basis chart, then unrestricted generic pure-label opens. No new giant matrix, no fake plane.

Consume parent strong q-frame and Gale grouping with baseline a, residual s for fixed q divisible s; every full block q/s common group directions, actual extra rank sm, remainder smaller, exact all-C marked min(PC,Cn+tG). Auxiliary count and actual last-vector realization/perturb unchanged. No additional nondivisible claim. Independent review requested of active-root physical expansions and a4 relation-space/path compatibility (complete finite symbolic circulation proof), in addition to parent consumed geometry.
