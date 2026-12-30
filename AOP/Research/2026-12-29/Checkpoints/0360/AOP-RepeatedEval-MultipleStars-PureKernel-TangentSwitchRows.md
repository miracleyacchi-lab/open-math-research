# Multiple repeated-evaluation stars: genuine pure kernel and exact tangent switching

30 December 2026 JST. Exact extension of AOP-RepeatedEvalTuples-PureKernelSpan-BeyondProjectiveDim.md. It gives true pure radial quotients with widths q=S0+h potentially as large as Θ(S0²) for comparable triple factors, all selected individual reduced tangents rank S0, and explicitly structured switch rows. The weighted multi-owner maximum-rank condition remains unproved, so this is NOT a global AOP closure.

## 1. Geometry and exact independent evaluation rows

Base vector dims a,b,c≥2, polynomial factor spaces A=C[t]_{<a}, B=C[t]_{<b}, C=C[t]_{<c}, N=abc,S0=a+b+c−3. Choose S0 distinct old nodes λ_s. Denote K the kernel of their diagonal evaluation forms on A⊗B⊗C. The old forms independent (products span univariate degrees through S0), dim K=N−S0. By the audited elementary full-spark pure kernel lemma, K spanned by old saturated partition pure products: partition old node labels into I_A,I_B,I_C of sizes a−1,b−1,c−1, use corresponding monic root polynomials P_{I_A}, etc. Every such mark has full true reduced tangent rank S0 on old quotient, because each old node has exactly one assigned factor root and no other zero.

Choose m distinct old beta nodes β_1,…,β_m, with 1≤m≤c−1. For each j choose a set A_j of old anchor nodes disjoint from ALL beta nodes, with h_j=|A_j|≤a+b−3. Anchor sets of different j MAY overlap (the extra evaluation tuples remain distinct because beta differs). Add all actual eval-product rows at triples (α,α,β_j), α∈A_j. Total h=Σh_j. Claim these h extra linear forms independent modulo old rows; new quotient width q=S0+h, kernel dimension N−q. Moreover kernel spanned by genuine old saturated partition pure products satisfying every new row.

Define actual linear map

    ρ:K→⊕_{j=1}^m (A⊗B),   f ↦ (f(t_A,t_B,β_j))_j.

Its kernel consists of K tensors whose C-factor lies in the subspace of polynomials divisible by ∏(t−β_j), dimension c−m. Removing these mandatory C roots makes the remaining S0−m old diagonal evaluations nonzero multiples of ordinary evaluations in shrunken factors a,b,c−m. Their projective dimension sum is S0−m, so independent (evaluation products span univariate degrees through that amount). Hence

    dim kerρ = ab(c−m) − (S0−m).

It is pure-spanned by the elementary saturated partition lemma in shrunken factors, lifted to actual old partitions with EVERY beta assigned to C. This remains valid for c−m=1, singleton factor (root capacity0), since ordinary fullspark partition proof allows that. Such old pure points automatically satisfy every extra row.

Each component of ρ lies in H_j=ker diagonal pair evaluation (β_j,β_j) on A⊗B, because its corresponding old diagonal evaluation was zero. Dimension difference

    dim K−dim kerρ = m(ab−1) = dim ⊕H_j

proves ρ onto the full direct sum; no assumed generic separate image directions.

In component j the extra h_j constraints are diagonal pair evaluations at its distinct anchors A_j, in addition to the already-zero β_j diagonal. These h_j+1≤a+b−2 evals independent (products span degrees through a+b−2) and their joint kernel H'_j⊂H_j is pure-spanned by the audited 2-factor pure evaluation lemma. Therefore the h extra rows on K are independent across the separate components of the onto ρ, and the new kernel K_new is ρ^{-1}(⊕ H'_j), dim N−S0−h.

## 2. True pure spanning of K_new, all extra rows jointly

For each j separately we exhibit actual old saturated partitions satisfying ALL new rows whose images under ρ span exactly H'_j supported in the j-th component, with other components zero.

Assign all other beta labels β_l (l≠j) to C roots, but not β_j. Distribute the mandatory set {β_j}∪A_j between A and B by any feasible partition I,J (|I|≤a−1,|J|≤b−1). Their root-subspace product is one of the spanning pure subspaces of H'_j by its 2-factor pure evaluation lemma. Want all of this subspace represented in span of images of actual old partitions.

After these mandatory assignments, remaining A and B root capacities are u=a−1−|I| and v=b−1−|J|. Remaining C capacity is (c−1)−(m−1)=c−m≥1. The remaining old labels (excluding mandatory I,J and other betas assigned C) number exactly u+v+c−m. Choose any v of them as extra B roots; choose any u of the remaining as extra A roots; put all others in C. This is an actual old saturated partition. For any such choice C(β_j) nonzero, because β_j assigned to A or B. Thus the j-th tensor projection is nonzero scalar times the A,B full root-polynomial product; all other ρ_l images zero because those β_l are C roots. Every extra row of family j vanishes since all its anchors in A/B root sets; every other family's extras vanish since its beta_j in C. Thus these are actual pure points in K_new.

After dividing the mandatory root polynomials from A and B, the span of these images is full residual tensor C[t]_{≤u}⊗C[t]_{≤v}: fix a choice of v B roots, then A can choose u roots from at least u+1 remaining labels (c−m≥1). Polynomials taking all but one of u+1 distinct roots span degree≤u (evaluate at those nodes). Thus the entire A multiplier space occurs with that B multiplier. Vary B roots across the full remaining pool, which has at least v+1 labels, similarly spans all degree≤v. Scalar C(β_j) varies nonzero but irrelevant to linear span. Therefore the entire mandatory subspace A_I⊗B_J is spanned by actual images. Sum over feasible I,J of {β_j}∪A_j, giving H'_j by pure evaluation kernel lemma. This remains valid if u or v zero, and if some anchors overlap with other stars: other families are already killed by their beta C roots, and all anchors avoid beta labels by assumption.

Now kerρ already pure-spanned by old partitions all betas in C, satisfying all extra rows. The exhibited j-supported images span ⊕ H'_j, while all their preimages are genuine pure points in K_new. For any element of K_new, subtract linear combination of these pure points to make image zero, then represent remaining kerρ by its pure spanning set. Thus K_new pure-spanned. Select exactly N−q independent pure radial marks from this finite actual old partition spanning set. Every selected constituent retains full true reduced S0 tangent rank on old rows, hence in q quotient (no source loss). No abstract quotient or extra nonphysical linear mark introduced.

This proof uses actual polynomial evaluation spaces and ordinary linear span/integer partitions only; no Bertini, normality, or Koszul required.

## 3. Exact reduced tangent switch rows

For any old saturated pure partition product satisfying all extras, use true reduced tangent coordinates x_s indexed by old node labels. If s is assigned to factor i, x_s is variation of that factor evaluated at λ_s times the nonzero values of the other factors there. These S0 coordinates are independent (the g_i−1 root evaluations independent in each factor). The old quotient row s is exactly x_s.

For an extra row (α,α,β_j):
* If β_j not in I_C, its C evaluation is nonzero. To annihilate this row, α must be in I_A or I_B (not I_C). There is exactly one zero factor there, and derivative of the extra row equals
      [P_{I_C}(β_j)/P_{I_C}(α)] x_α,
  a nonzero scalar copy of the old α variable.
* If β_j in I_C and α in I_C, factors A,B nonzero at α, third zero at β_j. Derivative equals
      [P_{I_A}(α) P_{I_B}(α)/(P_{I_A}(β_j)P_{I_B}(β_j))] x_{β_j},
  a nonzero scalar copy of the old beta variable.
* If β_j in I_C and α outside I_C, extra tuple has two zero factors, derivative zero.

These are the exact true tangent image rows of any retained partition mark. Each label's extra row either copies an old alpha, copies an old beta, or is zero, depending on its actual root partition. Crucially these are physical coefficient ratios of actual polynomial evaluations; they are not arbitrary graph-matrix entries. Tensor with the label's single actual last vector to get its true weighted component matrix.

## 4. Remaining weighted rank condition, explicit star reduction

No maximum mixed rank follows just from individual tangent full rank. We record a promising exact structured subproblem. Suppose for simplicity anchor sets form disjoint groups, every nonbeta old label one anchor, all stars same size L=h_j+1, so S0=mL and q=m(2L−1). At perfect local width D=L t, active count M=(2L−1)t. In one star let X owners be those where beta outside C (all that star's anchors outside C), Y owners beta in C. In X type, anchor columns have graph lines (old α,extra α), beta column old only; in Y type, each anchor old only and beta column may copy extras of its C-assigned anchors. For full column independence X owners' beta-only columns require #X≤D, so #Y≥(L−1)t. In the minimal case #X=D,#Y=(L−1)t, choose X last vectors coordinate basis as local witness and Y actual last matrix Z of rank (L−1)t. Let P be any t×D matrix annihilating im Z. For anchor α write Γ_α diagonal of the physical X slopes C(β)/C(α), and d_α vector of physical Y beta→extra slopes (zero if anchor not in that owner's C roots). After quotient by X anchor graphs and Y old anchor directions, the residual beta transfer has actual block

    P Γ_α^{-1} Z diag(d_α),

t rows by (L−1)t columns, stack across L−1 anchors. Exact weighted rank needed is full (L−1)t. This is a real same-owner matrix with common physical Z, actual C-root-dependent slopes, not arbitrary matrices; finite common opens may allow different local last witnesses for different stars, but actual owner root assignments must work jointly.

For a star with t=1 and each Y owner matched to one distinct C-anchor, one potential actual route is choose varied X C-polynomial root sets so ratios C_X(α)/C_X(β) are suitably Cauchy (replace one common root with another). But the sets must simultaneously satisfy all other star constraints and each owner exact c−1 C roots, and d_α zero patterns coupled. Mere separate nonzero rows or generic free slopes do not establish full block rank. This explicit weighted switch problem is saved as an unresolved gate, not promoted. The pure kernel and individual full tangent theorem above are independently valid regardless of this gate.
