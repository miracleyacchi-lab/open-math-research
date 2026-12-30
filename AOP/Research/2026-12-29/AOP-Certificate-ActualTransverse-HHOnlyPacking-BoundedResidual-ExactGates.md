# Actual simultaneous HH-only/LH/HL transverse repair: bounded residual at fixed core, explicit graph gates

This builds on the true all-mark ineffective compatibility factorization and simultaneous strip detector theorem. By designing a special connected simple coordinate graph, all but a bounded number of true physical transverse owner directions are repaired, with an exact actual rank proof. This is NOT yet the full AOP rank conjecture; the remaining bounded residual is explicit.

## 1. Literal arithmetic and graph design gates

Let W be a fixed physical core dimension M with w=sum of projective factor dimensions, C=w−1≥1. Let actual large vector widths a≤b and rank r with p=floor(r/a), q=floor(r/b), p+q=M−1, p≥q≥max(3,C+1). Let h=r−pa,l=a−h,k=r−qb,m=b−k be the high/low vertex counts, positive. Assume the true lower sign Δ=Mab−r(a+b+C)≥0. Set

    E = r−l p−m q
      = h(p+1)−m q
      = k(q+1)−l p       (HH owner count in a no-LL graph).

Assume 0<E≤k, and enough dimensions for the near-uniform construction below. Put n=floor(m q/(p+1)), s=m q mod(p+1), require n≥1 and h≥n+1. Assign high-row HL-degrees as follows:
* If s>0: n high rows have HL degree p+1, one mixed row HL degree s, and all other high rows HL degree0.
* If s=0: take n−1 rows HL degree p+1, two mixed rows HL degrees p and 1, and all other high rows HL degree0; require enough rows to do so.

Both assignments give total mq. All positive-HL rows except one or two are HL-only, and exactly

    h0=h−n−1

rows are HH-only, each with p+1 HH owners. The remaining HH owners belonging to mixed rows have count E_mix=E−h0(p+1), with 1≤E_mix≤p+1. This adjustment deliberately supplies at least one actual mixed row connecting the components. Require n+1≤h, p+1≤m (for simple HL realization), q≤n+1, and mq≥m+n. The last ensures the HL graph on its n+1 positive-HL rows and all m low cols can be connected.

Define d0=p C, e0=q C, m'=m−d0>0. Let

    g_max=floor(m'/(C(p+1)))≥1,
    R=ceil(h0/g_max), or R=0 if h0=0.

Require l−e0≥R. These R low rows will be reserved for HH detector packing. If R=0 no HH-only detectors are needed and the preceding strip theorem already provides the result below.

Because E≤k, assign the E HH incidences (with specified row degrees) to distinct high cols, at most ONE HH owner in each high col. This chooses E high cols with HH and k−E without HH. Assume

    k−E ≥ p R,
    l−R ≥ q+1,   p≤k,
    (l−R)p ≥ (l−R)+k−1.

Choose R distinct reserved low rows and assign their p LH edges to pR distinct high cols WITHOUT HH. Thus no reserved low row has a neighbor high col containing any HH owner. All these high cols originally require q+1 LH owners, so after these assignments their remaining LH degree is q. Every high col with HH already requires q LH owners, and the other unused no-HH cols require q+1. The remaining l−R low rows have degree p each; their required col degrees are exactly near-uniform q/q+1, total (l−R)p. They have a simple realization by consecutive cyclic stubs, relabeling high cols to match the near-uniform multiset. The count and positivity conditions allow making this residual LH graph connected by the earlier two-switch of a non-bridge cycle edge and an edge in another component, entirely among these nonreserved rows. Then add the reserved rows, attached to it. This proves the full LH graph connected without changing the reserved-neighbor condition.

Construct the HL graph using the specified n+1 positive-HL rows and all low cols. Cyclic consecutive assignment of their specified row lengths yields near-uniform low-col degrees, exactly q because total mq. All vertices positive, row lengths ≤m, and the edge count gate allows the same two-switch connection. Then add the previously chosen HH edges (simple, since each high col receives at most one and these sectors are disjoint). At least one mixed high row has HH and HL, connecting the HL graph to the LH graph (every high col belongs to the latter). HH-only rows attach by their HH edges. Thus the full mark graph is simple connected, has the exact near-uniform row/col degrees and no LL owner, and has the two special properties needed below: most high rows are pure one sector, and reserved low rows have no HH-containing high-col neighbors. This is an actual finite constructive graph gate, not an inferred property of every pure format.

## 2. Strip detectors and constants

Use the exact effective all-mark theorem. Choose effective primary X,Y attaining the full virtual curve-only compatibility T0 on any required rectangular subsets; all additional physical motions below are ineffective and leave that exact compatibility unchanged.

Reserve low-col strip V0 of d0=pC indices; reserve low-row strip U0 of e0=qC indices disjoint from the R reserved HH packing rows U_H. By the previous strip theorem, actual ineffective Y_LH supported only on V0 can simultaneously give all l p LH owner transverse detectors full square rank on the l×d0 strip. Actual ineffective X_HL supported only on U0 similarly gives all HL detectors outside V0 full square rank on U0×(remaining low cols). We may and do set X_HL=0 in every HH-only high row, since there are no HL owners in those rows, and the preceding local rank-open proof only needs motion variables in the high rows incident to HL owners. The global column-motion choices Y_LH may still be nonzero in high cols with an HH owner (these high cols also have LH owners). Count

    D0=l d0 + (m−d0)e0
      = C(l p+m q)−d0 e0.

The only unrepaired HL owner positions from this step are those in V0, exactly q d0 such owners, with C q d0=d0 e0 omitted transverse directions.

## 3. Actual HH-only detector blocks, local physical surjectivity

Partition the h0 HH-only high rows into R groups of g_max rows each except possibly the last group, and assign each group one distinct reserved low row u∈U_H. In its corresponding reserved row, assign C distinct unused low-col indices outside V0 to EACH HH owner in the group, disjoint between owners. This fits by g_max C(p+1)≤m'. Each high col has at most one HH owner, so different owners never need conflicting B motion assignments in the same high col. For an HH-only high row i choose its actual extra ineffective X_HH motions only toward its assigned single reserved low row u. For each of its HH owners e=(i,j), choose extra ineffective Y_HH in its high col j only toward its C allocated low cols v. For high cols whose sole HH owner is a mixed-row owner (unrepaired), choose Y_HH=0. These are all true scalar motions in the effective kernels.

Fix such an owner e root τ_e. By the ineffective polynomial formula the transverse mixed-order polynomial for a chosen LL coefficient c_uv, using both these motions, is

    (z−ω) R_e(z) S_e,v(z),
    ω=γ/(H_u K_v),
    R_e=U_(i,u)−X_e E_u, S_e,v=V_(j,v)−Y_e D_v.

Here R_e belongs to H_p(E_u(0)) with root τ_e, and S_e,v to H_q(D_v(0)) with root τ_e. Both maps from actual ineffective polynomial motions to the respective root subspace are surjective: prescribe the desired polynomial vanishing at τ_e as U (or V), so the corresponding physical motion scalar at e is zero. All parameterizations are the real actual interpolation polynomials of the earlier source.

For the local rank argument take R_e of degree p, with simple nonzero roots including τ_e. The other p−1 roots can be varied generically by choosing its coefficients and the low-row product H_u (they only require their prescribed total product H_u/τ_e). This is genuine allowed freedom for the local rank-open: the low-row mark set is disjoint from this HH owner's marks, so its product can be prescribed nonzero freely by its edge labels. Likewise the low-col product K_v is independent of the fixed row/owner labels because there are no LL owners, so ω can be varied freely away from the finite excluded roots. The physical W curve spans W. Thus the full physical W tangent at the owner plus its p−1 other R_e root labels and v(ω) generically has span dimension min(M,w+p+1). For fixed such R_e, the polynomials (z−ω)R_e S_e,v as S_e,v varies are exactly the H_M polynomial subspace with roots of R_e, the extra root ω, and τ_e repeated (p+2 constraints). Proof by dividing by (z−ω)R_e: the remaining polynomial has degree≤q, the exact constant/top relation is D_v(0) (check products and signs, as in prior ineffective source), and must vanish at τ_e. Thus this space has dimension q−1 and actual transverse evaluation rank min(C,q−1)=C under the assumed gate. No abstract W vector substituted.

For the C allocated low cols v of this owner, choose independent actual ineffective Y_HH interpolation motions so their C transverse value vectors give a nonzero C×C minor. The same U_(i,u) is shared by other HH owners in that high row; for each individual owner's rank condition the just-given specialization witnesses a nonempty open involving those shared U variables and independent local Y variables. Intersect all such finitely many opens with the previous strip opens and actual generic vertex/edge conditions. This gives one common actual physical choice. Nondegeneracy of all local root divisors, label distinctness and rank conditions is on ordinary Zariski opens of the actual unrestricted edge parameter space and affine ineffective-motion variables; the earlier product-Cauchy effective rank open can be intersected as well.

For an HH-only owner e, its leading detector coefficients from X_HH,Y_HH have support ONLY on its C allocated cells, because the row i has just its assigned u in X_HH, and its high col j has just its own C target v in Y_HH (at most one HH owner per high col). Those allocated coordinate sets are disjoint across owners. Thus the matrix of these HH detectors on the selected cells is block diagonal and true full rank C h0(p+1). No generic omitted-submatrix assertion is required for this detector construction.

## 4. Joint detector elimination, with no hidden strip correction

Scale all extra ineffective X_HL and Y_LH strip motions by L^3, and all extra ineffective X_HH,Y_HH motions by L^2, with L large; keep primary effective motions fixed at scale1. The exact curve-only HH compatibility T0 is UNCHANGED for every L by the all-mark effective-kernel identity. First-order transverse LH/HL equations, divided by L^3, tend to their true strip detector rows of §2.

At an HH-only row i there is NO X_HL (because no HL owners), by our stated motion choice. Its second-order transverse equation may contain a term L^5 from X_HH paired with Y_LH, but that term is supported on the LH strip V0 in its own assigned reserved u row. In these particular reserved rows, Y_HH motions do not affect ANY of their LH owner detector equations: their LH owners belong exclusively to high cols without HH, where no Y_HH is chosen. Thus the LH detector equations of each reserved row have only the leading L^3 Y_LH strip terms plus bounded scale1 primary terms, with NO L^2 correction. They solve their V0 strip coefficients using the invertible block; use them to eliminate the L^5 HH strip terms. Any induced coefficient outside the strip is of size O(L^2), since the elimination multiplier is O(L^2) and the offstrip terms in those LH rows are O(1). There is no induced term of order L^4. This precise absence uses the reserved-neighbor graph property, not generic transversality.

The effective primary X scale1 paired with Y_LH L^3 contributes at most L^3 to the HH equation; primary motions with X_HH or Y_HH similarly have lower order than L^4. No X_HL contributes at this HH-only row. After the described legal row elimination and division by L^4, the HH-only transverse equations therefore tend EXACTLY to the selected X_HH,Y_HH detector matrix of §3. This uses the actual mixed ineffective formula; if an owner itself moves, its physical XY term is included in that polynomial, not discarded. The retained HL detector rows of §2 are unaffected at leading order by the L^2 X_HH; the latter are in HH-only high rows which in fact have no HL owner. LH/HL leading rows still occupy only S0, disjoint from all HH selected cells.

Thus limit of the combined transverse detector rows has square independent blocks on S0 and on the new HH selected coordinate cells. Crucially the limiting rows have ZERO support outside these selected cells (each strip block supports its strip, each HH owner its allocated C cells). All earlier curve-only T0 rows remain unchanged. Finite large L realizes the same rank lower bound by a nonzero combined minor.

To obtain rank for the original actual tangent equations at finite small ε, use the same pivot argument as in the preceding strip theorem: selected transverse LH/HL rows have first-order coefficients; selected HH rows have second-order coefficients (at any HH owner both baseline and first-order F_ij vanish, and A/B motion evaluations enter in the exact order2 expression). On eliminating the coordinate baseline curve-only pivots, their leading coefficients are precisely those detailed here; in particular arbitrary baseline LL corrections at first order cannot change order2 HH transverse data because HH first-order equations vanish on those homogeneous corrections in that sector until the prescribed mixed motion. The genuine curve-only compatibility rows are of order2. Divide actual residual rows by ε or ε² at finite ε then let ε→0, giving the combined leading detector and T0 matrix. The additional finite-L row operations above are legal invertible elimination/row scalings. Its nonzero minor persists at small finite ε. This is actual full W transverse detection, not rank of a model alone.

## 5. Exact complementary-rank gate, partial extra low row

The HH packing uses R−1 completely allocated groups of g_max HH-only high rows each, plus a last possibly partial group. Each of those first R−1 reserved rows has

    h_gap = m'−g_max C(p+1), 0≤h_gap<C(p+1)

unallocated low-col slots. We may conservatively discard these h_gap slots in the T0 rank lower bound. The complementary LL variables after the strip and selected HH detector pivots then contain a full rectangle with l−e0−R low rows and m' low cols, plus the unallocated cols of the last reserved low row. The size of this complementary set is

    lm − D0 − C h0(p+1) − (R−1)h_gap.

The normalized product-Cauchy T0 has generic max rank on this particular 'rectangle plus one partial extra row'. Proof: rank on the full rectangle and on that rectangle with the entire extra row is the expected rank by its all-rectangle theorem on the actual parameter family. If full rectangle already has enough rank hk nothing further is needed. Otherwise its row span is independent; adding the entire extra row increases rank by the appropriate min(number of its cols, remaining rank needed). There exists a subset of any prescribed number of extra-row positions attaining the corresponding min rank simply by basis extension. Permuting the low-col indices of the virtual matrix preserves the full rectangle row set and can move that subset into ANY specified partial extra-row column set of that cardinality. Hence the rank condition for this desired set is nonempty open in the virtual product parameters. This symmetry is used only to witness the virtual rank open on product parameters, not to change the actual graph. Those parameters can be assigned by the connected graph product map as in the prior proofs with constant low-col products, and then intersected with the true generic physical opens. This proves the partial-row rank gate without asserting arbitrary submatrix rank.

Assume the explicit arithmetic

    (R−1) h_gap ≤ d0 e0.

Then the complement size above is

    ≥ hk + Δ + C E_mix   ≥ hk

at true lower rank, because lm−hk=r C+Δ and D0+C h0(p+1)=C(r−E_mix)−d0e0. Therefore T0 has full hk rank on the complement of the selected detector coordinate pivots (using the stated rectangle-plus-partial-row subset), and is independent of all transverse detector rows counted here.

For reference this arithmetic gate is automatic if R≤2C+1 and p≥q≥3: holes <2 C²(p+1)≤C² p q=d0e0. At fixed W and true lower sign with positive fractions, one has E/m = h(p+1)/m−q≤2+1/p, since h/m≤a/b under θ_A+θ_B≤1 and a/b≤(q+1)/p. Thus for sufficiently large m the explicit condition

    C(2+1/p) m/(m−d0−C(p+1)) < 2C+1

implies R≤2C+1 by the greedy whole-star group packing formula. This is a transparent fixed-core size bound, not an unqualified statement about all dimensions.

## 6. Exact bounded-deficit conclusion

All counted detector directions now give a genuine full-W affine tangent rank lower bound:

    ambient rank ≥ Mab−lm + hk + D0 + C h0(p+1).

Using the exact arithmetic, this is

    affine rank ≥ r(a+b+C) − [ C E_mix + d0 e0 ].

We are at true lower rank, so the true expected rank is r(a+b+C), and the defect upper bound is the fixed-core constant C E_mix+p q C²≤C(p+1)+p q C². This repairs every LH owner, every HH-only owner, and HL owners outside V0, all jointly with the true full curve-only compatibility. Exactly C E_mix transverse directions at the mixed HH owners and p q C² transverse directions at the omitted HL owners are not counted in the lower bound. They remain genuine mathematical obligations; in particular no extrapolation to true full critical rank or to the upper critical can be claimed. The above bound does not force the actual defect to equal that constant.

No LL owners occur by construction. All literal graph gates, connectedness, available roots products and nonzero generic rank conditions were exhibited, rather than assuming arbitrary vertex densities or assigning independent W labels to both endpoints of a mark. No numerical scans or Lean assertion.