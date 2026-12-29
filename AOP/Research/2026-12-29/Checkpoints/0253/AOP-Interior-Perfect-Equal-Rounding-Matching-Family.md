# Perfect interior AOP formats from matched equal rounding defects

Characteristic-zero actual secant proof beyond fixed near-boundary layers, using AOP-Pure-Quotient-Triple-Intersection-Segre-Factorization.md (independent audit requested). Gives unconditional infinite four-factor family once that lemma accepted, and broader conditional base tangent criterion. Not full AOP.

## 1. General perfect-format criterion

Base Segre m≥2 nontrivial affine dimensions a_i, N=product, S=sum(a_i−1) even. Let T=2k+1≥3 be odd divisor of N, k≥1. Set last affine dimension
 d=2N/T−S,
 assume d≥S (hence positive even since T|N and S even), and suppose T generic base affine tangent spaces are independent (known at this rank by an actual base tangent witness). Desired expected rank is perfect integer
 r=Nd/(S+d)=T d/2.
Then q=N−r=T S/2=kS+S/2. Let σ=S/2, so 0<σ<S (S≥2), r≥N/2 and r≥T as d≥S≥2. For T≥5 this has layer h=q−S=(T−2)S/2>S−2, genuine interior outside near-boundary theorem.

Take r generic base pure marks p_i, common generic open with every prescribed subset of T tangent spaces independent (from hypothesis and permutation, finite conditions). Choose d/2 last-axis basis groups containing k+1 marks each (high), and d/2 groups of k marks each (low), total (d/2)(2k+1)=r. Last vector initially corresponding basis e_j per group. Quotient whole Jacobian by independent baseline pure fibers span(p_i)⊗C^d (last-factor tangent contributions; p_i independent since r<N and pure span generic). Base reduced quotient Q dimension q, each tangent quotient U_i dim S. For each high/low group their reduced tangent sum in Q has rank min(number of marks·S,q): before quotient, group tangent spaces plus radial lines of selected T marks independent by base hypothesis; then other generic pure marks project sum transversely until it spans. For each chosen high mark and its other k high marks and k low marks, exact same T active tangent base setup. Other r−T pure marks generic. Use prior triple lemma (all its hypotheses r≥N/2, q=kS+σ hold). Thus in the chosen high group its kernel K dim S−σ=σ, projection to selected mark A injective, low quotient Q/C dim σ, and actual transfer K→Q/C rank σ. This is true on common generic mark open for every high/low chosen matching by finite intersection (no simultaneous arbitrary geometric specialization required).

## 2. Genuine simultaneous first-order repair via disjoint equal matching

Initial reduced Jacobian is direct sum in last-axis basis, one block per group. High group full span Q with kernel dimension σ, low independent with cokernel dimension σ (no other kernel/coker); counts equal d/2. Match high groups bijectively to low groups. In each high group choose one actual marked point i (could fix first label). Replace its last vector e_H by e_H+ε e_L, where L its matched low group; all other last vectors fixed. This is a real allowable last-factor motion and each point remains pure and last vector nonzero. Baseline pure fibers independent of motion, so reduced tangent map F(ε) exactly linear in ε, with derivative on each high kernel only into its matched low target, given by selected mark component projection. No other matched kernel-to-coker entries. Each σ×σ edge map invertible by triple lemma; simultaneous induced map ker F(0)→coker F(0) block diagonal invertible. Standard Schur rank lemma: choose bases with F(0) identity on image block, zeros on kernel/coker. At finite ε its leading small-block term ε times induced derivative, nonzero determinant leading coefficient; hence full expected rank for some finite ε≠0. No arbitrary mixing assumption, only equal defects so one disjoint edge per group suffices.

Full tangent rank r d + q d = N d at perfect critical rank, thus expected generic dimension full. Since expected column count r(S+d)=N d exactly, witness columns independent too; deleting any subset of whole marked points proves expected rank for all smaller ranks. Adding arbitrary points proves ambient span for larger. Thus all secants of this format expected (actual full dimension rank classification at all integers). No need solve unequal rounding capacities.

## 3. Explicit unconditional unbounded four-factor family

Let T odd≥5, L odd≥T. Take base affine dimensions (T,T,L), so
 N=T² L,
 S=2T+L−3 even,
 d=2T L−(2T+L−3)=(2T−1)L−2T+3 even,
 d≥S since (T−1)L−2T+3>0,
 d≤N−S since 2N/T≤N, so does lie in balanced (non-unbalanced) natural range.
Base T tangent witness: coordinate pure marks with triple indices (i,i,i), i=1,...,T. Distinct marks Hamming distance3, and each affine tangent is span of coordinate monomials differing in at most one index from its mark. Hence their coordinate tangent supports pairwise disjoint, all size S+1, basis simplex columns independent, total T(S+1). This is an actual exact witness, generic rank nonzero minor by polynomial openness, no external base result required.

By §1–2 all secants expected for affine four-factor formats
 (T,T,L,(2T−1)L−2T+3), T,L odd, 5≤T≤L.
For projective notation subtract one from each entry. Critical perfect rank r=T d/2, quotient q=T S/2. h=(T−2)S/2>S−2, genuinely new interior scope relative to prior AOP near-boundary theorem. For example T=5,L=5 gives (5,5,5,38), r=95, N=125,S=12,q=30,h=18>S−2=10. More generally can use any base with T genuine independent affine tangents and displayed even/divisibility/d≥S conditions, e.g. at least three axes dims≥T (other axes fixed coordinate marks), but do not assume unknown base independence.

This theorem uses only algebraic actual base point and tangent geometry; whether already covered by an older general literature theorem needs separate comparison, no priority claim. The unequal defect case σ≠S/2 and nonperfect critical ranks not inferred.
