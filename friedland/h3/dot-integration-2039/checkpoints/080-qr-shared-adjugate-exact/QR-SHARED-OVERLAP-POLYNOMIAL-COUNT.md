# Exact original shared-cell B2 count by finite polynomial pivot charts

Mathematical lemma and Lean design (not yet accepted Lean). This is V24 §7.63 shared-cell overlap, NOT the weaker single-owner count. It consumes a true all-polynomial same-peak incidence witness, stated below. It does not prove that witness from the original finite marked record bank (separate physical task).

## 1. Abstract lemma with literal physical row count

Let V=C^E, k marked owners. Let R be the actual physical record set: N private rows and B=k(k-1) ordered shared rows, where N=k(L-2(k-1)), R=N+B. Every private row has exactly one owner; every shared row has exactly two different owners. Each owner's own rows consist of exactly L physical cells. Thus N+2B=kL. No copied shared row is added. Assume 0≤g≤p≤E and 0≤d≤g, 2g-d≤p (for actual incidence this last inequality follows from the pair sum). Let z=E-p,w=p-g. Let D≥0 be the number of extra linear forms. The case k=1 has B=0, and needs no pair-sum inequality.

Input: for EVERY nonzero polynomial in the coordinates of actual record A∈C^(R×E) and linear form coefficient array Λ∈C^(D×Q), #Q=E^p (all maps Fin p→Fin E, including noninjective), there is an evaluation with:
* a p-dimensional subspace Z⊂V;
* g-dimensional subspaces Z_i⊂Z, one per actual marked owner;
* dim(Z_i∩Z_j)≤d for each distinct shared-row owner pair;
* each A_row annihilates EVERY one of its owner's Z_i, simultaneously both owners for a shared row;
* a full-rank frame F:E×p with range Z; Λ_h annihilates the Plücker vector (det(F[s,id])) indexed by s:Fin p→Fin E;
and the polynomial evaluates nonzero at this SAME A,Λ.

Then
    D+N*g+B*(2*g-d) ≤ p*z+k*g*w.
As N+2B=kL, this is
    D+k*(L-w)*g ≤ p*(E-p)+k*(k-1)*d.
No density of the abstract Grassmann choice, no arbitrary independent projected row variables at actual evaluations is inferred. The hypothesis is precisely the all-polynomial incidence condition; the output is a necessary inequality.

## 2. Finite coordinate Grassmann charts

Choose a coordinate p-set H of E on which an actual basis of Z restricts invertibly. Normalize the frame F to identity on H. This changes the Plücker vector by a nonzero common scalar, so Λ annihilation unchanged. Residual coordinate block has pz unconstrained variables. Every actual Z belongs to one of finitely many charts. For each i, in coordinates H of Z choose a coordinate g-set G_i of H on which Z_i restricts invertibly. Normalize to identity there; residual (p-g)×g independent variables. The actual ambient frame C_i of Z_i is F times this normalized coordinate graph. Its entries are polynomial in these pz+kgw parameters, and each actual family Z,Z_i admits these chart coordinates jointly with no extra parameters.

There is an ordered map s0:Fin p→Fin E selecting H in normalized order, with det(F[s0,id])=1. On this chart, for every h, set Λ_h(s0)=-Σ_(s≠s0) Λ_h(s) det(F[s,id]); keep Λ_h(s), s≠s0, as independent input variables. This polynomial formula parametrizes every Λ satisfying the actual Plücker constraint. There are exactly D*(E^p-1) variables, not one denominator variable per form. Even p=0 works with the unique empty minor determinant1.

## 3. Private and shared row chart, polynomial adjugate trick

For each actual private row ρ of owner i choose cρ=g columns of C_i (all g). For each shared ρ with owners i,j form the single joined actual frame [C_i C_j]. Its rank is 2g-d_ij≥2g-d, hence choose cρ=2g-d independent columns from that joined frame. This finite column-index selection does not enlarge the record array. In both cases choose a coordinate cρ-set Iρ so the square restricted frame has nonzero determinant. Such a set exists since the selected columns are linearly independent. Let Jρ be its complement of size E-cρ.

Transpose this frame to get cρ independent linear equations on one physical row vector Aρ. In chosen coordinate order write Pρ Aρ|Iρ + Qρ Aρ|Jρ=0; Pρ is true square cρ×cρ transpose pivot, Qρ cρ×(E-cρ) transpose free block. Entries of Pρ,Qρ are polynomials in precisely the common graph coordinates from §2. Put Δρ=det Pρ. For E-cρ FREE VARIABLES yρ, define polynomial outputs
    Aρ|Jρ := Δρ yρ,
    Aρ|Iρ := -adj(Pρ) Qρ yρ.
This is a polynomial map on same affine parameter space, with no rational variables. Equation follows from P adj(P)=ΔI. Conversely at every actual incidence with Δρ≠0, choose yρ=Δρ^{-1} Aρ|Jρ, uniquely fixing these free variables. Multiplying actual equation by adj(Pρ) shows Aρ|Iρ equals displayed expression exactly. Hence all admissible values of this *one* physical row are represented. For shared rows use a subset of two-owner constraints, so extra true constraints can be ignored (covering set may be larger). Never impose a fictional independent copy of that row for the second owner. The case cρ=0 uses empty pivot det1 and no dependent coordinates; cρ=E uses no free coords, and actual zero solution is recovered. These formulas also work when chart polynomials vanish outside chosen nonvanishing chart: only coverage at actual nonzero pivots is needed.

Each projected row uses exactly E-cρ parameters. Common graph coordinates used for all rows; free parameters for different physical rows are independent. All selections H,G_i, selected frame columns, Iρ and orderings finite, so actual incidence records (A,Λ) contained in union of finitely many polynomial maps from affine spaces with EXACT SAME input dimension
  T = pz+kgw + N(E-g)+B(E-2g+d) + D(E^p-1).
Output coordinates dimension U=(N+B)E+D E^p. This is literal dimension comparison, not a generic upper bound guessed from separate marginal rank.

## 4. Elementary finite polynomial image obstruction

If T<U, for each of the finitely many polynomial maps f:C^T→C^U there is a nonzero polynomial q_f on C^U vanishing on image. Proof: if deg f_i≤d0, monomials in U output variables of total degree ≤n give binom(n+U,U) pulled-back polynomials of total degree ≤d0*n in T input variables, a space of dimension binom(d0*n+T,T). For n sufficiently large former strictly exceeds latter since U>T. A nonzero linear combination of distinct output monomials pulls back to zero. T=0 uses constant outputs; constant polynomial maps admit obvious nonzero vanishing coordinate difference. Thus product over finite charts of q_f is a NONZERO polynomial (integral domain) vanishing on the union, contradicting §1.

Result U≤T rearranges exactly to claimed B2 inequality. No smoothness or uniform chart pivot assumption. Existing original Lean theorem RectangularH3.SharedSpine.finite_polynomial_images_proper_monomial_count is intended dimension obstruction. Graph frames from original paperGraphFrame1442 and normalized Λ from paperLambdaChart1442 reusable after exact type inspection; per-row adjugate map is only new chart ingredient.

## 5. Same-profile pair cap (V24 §7.59), not weak abstract count

In *actual* original profile P0,S_i,S,Z,Z_i=Z∩K_i, generic uniform prefix dimensions V_j for all distinct j labels on same layer. Let t terminal prefix length, t≥2, all t-fold intersections zero. Write α_j=dim V_{j-1}-dim V_j. Uniformity and restriction to smaller subspace give α_1=w≥α_2≥...≥α_t≥0. Then g=p-w=Σ_(j=2..t) α_j ≤ (t-1) α_2. Therefore for ANY pair,
  d_ij = g-α_2 ≤ g-ceil(g/(t-1)).
This uses t-fold zero and simultaneous uniform dimensions; not arbitrary subspace intersections, not merely equal individual g.

Independently, with two genuine physical labels (their two x factors and two y factors independent), forms in K_i∩K_j descend to (a-2)×(b-2) product space. Remaining r-2 actual pure products attain rank min(r-2,(a-2)(b-2)) on nonempty polynomial open (choose coordinate products in quotient; if more points add arbitrary labels). This property for all finite pairs can be pulled to common actual raw polynomial open and intersected with original peak conditions (not assuming special marked basis itself is generic). Hence dim(Z_i∩Z_j)≤dim(K_i∩K_j)≤max(E-2L+2,0).
Take d=min(g-ceil(g/(t-1)),max(E-2L+2,0)). Then abstract count gives exactly B2=k(k-1)d.

## 6. Exact Lean reuse and still-open glue

Raw source inspection:
* paper_shared_contact_count1442, paper_assigned_cell_physical_obstruction1442, paperCellTest_physical1442 in Actual683, exact raw RawPhysicalSharedSupportAndArms.log SHA60c91906...: rows (I×J)⊕U; only each (i,j) row has SINGLE owner annihilating Pi_i. No second owner count.
* paper_enlarged_original_all_cell_inputs_profile0322 in UpperCanonical193 (same raw log) starts all-q polynomial raw record B with uniform annihilation only for designated (i,j) rows and returns abstract PaperEnlargedCellInput0259 existential. That output alone does NOT preserve raw physical factors/N or any further shared-owner conditions. Cannot establish §1 by treating its K,T as actual raw data or assigning two copies of a row.
* paper_any_k_same_expanded_original_profile_gives_both_strong_bounds exact raw in RawAnyKSameProfileStrongBounds.log SHA4dcad42c... direct deps...3c8bfccb... requires w≥h+(a-1) and native common-dx full mark bank, yields loss-free inequalities. Not intended V24 small-w overlap.
* Already formulated broad original polynomial record qrFullOwnedPoly2039 has literal shared cross row P_{i,j} and proofs annihilating BOTH raw K_i and K_j for EVERY raw evaluation. Original all-q physical record cone construction is prior QR-ORIGINAL-RECORD-RATIONAL-CHART.md and common actual pair matrices. This yields all-q seed after actual pair certificates and common open. That proof distinct.
* Needed next: strengthen old paper_cell_open_on_actual_peak0254/same-peak raw chart glue, or reconstruct source from exact raw signature, to produce SAME actual raw evaluation u,F,N,R0 for broad record P and generic λ, retaining pairwise owner annihilation and uniform t/pair gates on original peak. Do not infer from only abstract weak output. Use raw polynomial open product so actual physical pair-rank condition and terminal flag at same u,F, then apply chart §1 with D=max(1+rw-cp,0). There needs also exact all-q extension to joint coefficients Λ (can be obtained if actual D-test movement kept). Separate original B1 actual multi-owner direct/overlap count still needed; weak B2 alone excludes 0 of596 selected QR cells, exact B1+exact B2 arithmetic excludes all596.

This note is only rigorous mathematical abstract shared-cell polynomial count and exact required same-peak interface. Proof does not assert equation (50) for any unverified physical bank, nor new GridSpan or FA closure.
