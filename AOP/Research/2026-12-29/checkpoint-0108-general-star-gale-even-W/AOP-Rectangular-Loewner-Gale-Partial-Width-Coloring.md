# Rectangular Loewner–Gale reduction and finite Cauchy coloring criterion for every partial relation width

Characteristic-zero symbolic reduction, separate from the full-square duality and the small-e H repair. The result gives an explicit finite sufficient condition for maximal leading scalar-pole rank, and in the pole-column-full case completes the actual narrow reverse-core optimal partial column witness. It does not assert that the finite condition holds for all parameters or that the regular H rows are always independent on a nontrivial pole kernel.

## 1. Exact rectangular dual kernel correspondence

In the actual reverse-core partial-width quotient, take t=h+k≥h+1, 2≤e<h, K selected active extra labels, and use the exact normalized leading scalar-pole map after eliminating h scalar-fiber variables per extra:

 M: (x_j∈C^e)_{j=1}^t → ([Σ_{j≠m}D_mj (b^m·x_j)y_j] mod span y_m)_{m active},
 D_mj=(a_m−a_j)/(λ_m−λ_j).

Here Y has normalized columns y_j in C^{h+1} with first rows 1,a, full row rank; a_j and λ_j each pairwise distinct. All inactive extra b rows zero; inactive target leading pole outputs vanish. All these objects were derived from the genuine projected tangent motion, see earlier reverse-core notes. In this theorem assume K>e, put κ=K−e≥1, and take B the K×e active row matrix full column rank. Let P (K×κ) have full rank and im B=ker P^T, with each p_m row nonzero. Let Z (t×(k−1)) be a basis matrix of ker Y, with rows z_j, necessarily Σz=Σa z=0.

For a kernel element set X=BΘ, with t source component columns. At active target m, passing to the Y-coordinate relation shows there is unique u_m∈C^{k−1} with off-own entries

 X_mj=E_mj(z_j·u_m), j≠m, E_mj=(λ_m−λ_j)/(a_m−a_j).

At active j enforce P^T X_col j=0 by eliminating its unique diagonal entry X_jj; nonzero p_j makes this equivalent to the vanishing of Σ_{m active,m≠j} E_mj(z_j·u_m)p_m modulo span p_j. At inactive j there is no diagonal variable because row m only active; the full sum must vanish in C^κ. Conversely these dual equations reconstruct unique off-diagonal and active diagonal X satisfying its column constraints, hence unique Θ because B is a basis of ker P^T; the original quotient equations follow. If u=0, all offdiagonals zero and constraints with p_j≠0 force every own X_jj=0. Thus EXACT bijective kernels.

The dual source dimension is K(k−1); target dimension κ t−K (κ−1 for active target, κ otherwise), whose difference (source minus target) is e t−hK. This retains both signs and all active/inactive diagonal distinctions. If k=1 dual source is zero and the original pole injective whenever K>e (if that count occurs); below assume k≥2.

## 2. Finite coloring of Gale rows with all moment constraints exact

Partition the t labels into k−1 colors, color g having n_g≥3 labels, A_g active among them, Σn_g=t, ΣA_g=K. For each color take its Z rows nonzero scalar multiples of the corresponding basis vector e_g. The scalars can be chosen so that their sum and their a-weighted sum are both zero in every color: any group of ≥3 distinct a has two-row relation kernel with each coordinate variable nonzero somewhere (use three chosen labels), so choose a vector outside finitely many coordinate hyperplanes. Thus Z full column rank, both global Gale constraints exact. Then choose Y rows basis of ker Z^T beginning 1,a. Every column is an actual normalized nonzero B vector. Scaling z rows is harmless for dual blocks.

The dual splits by each source component g independently. In color g, target dimension d_g=κ n_g−A_g, source dimension K (one scalar per active label). For that individual color one can choose P coordinate rows p_m=e_i (i=1,...,κ) by assigning every active label to one of κ bins, all bins nonempty. The target equations at j of color g lose exactly its own bin coordinate when j active, and no coordinate when inactive. Thus bin i has M_i source scalars and n_g−a_i target scalar equations, where a_i is the number of color-g active labels placed in bin i. This is a pure disjoint Cauchy block: source labels in the bin and target labels not in the bin are disjoint. For its rank choose λ equal to 1 on its source labels and 0 on its target labels, so E is exactly reciprocal a difference; Cauchy submatrices have full min(M_i,n_g−a_i) rank. This is a witness of a nonzero minor in unrestricted λ variables and permits distinct λ by perturbation. All bin rank opens may be intersected for the same fixed coordinate P, even if their convenient witness λ assignments differ. Then the color's rank minor is a nonempty open in unrestricted P,λ. Across different colors the convenient coordinate P assignments may differ; again intersect finitely many nonempty opens on the common irreducible affine parameter space. Impose generic P full rank and every row nonzero, and every row of the associated B nonzero (deleting any P row still rank κ is nonempty generic since K>κ). Thus every selected active b indeed active, no zero-row issue at the convenient specialization. No simultaneous incompatible fiber specialization is assumed.

## 3. Explicit integer gates for the color ranks

For color g, assign weights 2 to its A=A_g active labels and weight 1 to remaining K−A active labels; bin total is M_i+a_i. Put n=n_g. These elementary sufficient (indeed exact for bin-capacity or bin-covering) conditions ensure rank min(K,d_g):

- If d_g≥K: require A≤κ floor(n/2). The inequality d_g≥K is exactly total weight K+A≤κ n. Place all weight2 labels in bins with capacity floor(n/2) each, then place weight1 labels into remaining capacity. Every bin M_i+a_i≤n, so every bin Cauchy block injective. Bins can all be made nonempty since K≥κ: if one empty and another has ≥2 labels, move any one (weight≤2≤n) into empty bin; source overflow cannot result. Thus rank K.
- If d_g≤K and n even: total K+A≥κ n suffices. Distribute weight2 labels to reduce light requirement up to n/2 heavy per bin, then choose enough weight1 labels to reach n in each; the minimal light demand is max(0,κ n−2A)≤K−A. Leftover labels anywhere. Every bin M_i+a_i≥n, so every bin Cauchy block row-full, rank sum d_g.
- If d_g≤K and n odd: in addition require K≥κ ceil(n/2). First distribute at most floor(n/2) heavy per bin, then extra heavy one per bin if available to cover its final odd unit. The minimum light demand is max(0,κ n−2A,κ ceil(n/2)−A) (verify separately before/after all bins reach floor(n/2) heavy). Both stated inequalities make it ≤K−A. Fill remaining demand with light labels, distribute leftovers anywhere. Again every bin row-full, rank d_g.

Under these gates color by color the actual dual rank is exactly Σ_g min(K,d_g), because the decomposition gives this upper bound and the preceding nonzero-open proofs give simultaneous equality. Thus ORIGINAL pole rank is exactly

  e t − K(k−1) + Σ_g min(K,κ n_g−A_g).

In particular if all d_g≥K, pole injective. If all d_g≤K, pole full-row (hK). Mixed signs provide a precise lower bound equal to that rank for this specialization even when the global expected pole rank is not reached. These are finite constructive conditions on h,k,e,K and integer color sizes, not numerical samples. They can be checked by enumerating n_g,A_g or integer dynamic programming under the stated sums. No assertion that failure of this sufficient condition disproves the actual pole rank.

## 4. Actual partial witness consequence and remaining obligation

At K=ceil(e q0/h)−2(e+1) with κ≥1, if the finite coloring satisfies all d_g≥K and its bin gate, the leading pole map alone is injective. Thus the actual projected reverse-core tangent repair has full source rank after the ordinary h-fiber eliminations; choose finite ζ, internally distinct C_{i,r}, actual A-motion ε exactly as in previous audited reverse-core proof. The generic conormal rank identification and subsequent h-tail extension give the optimal partial column witness with no H dependence. This applies to every h,k,e satisfying the explicit finite gate, regardless of the wide L(h+1) construction. In row-full pole case, however, exact optimal partial row witness additionally requires the 2(h−e) regular H rows to have independent images on the actual pole kernel, except when zero. The earlier small-e proof establishes this under its separate count gate, not merely by this dual rank. For column counts with positive D, regular H injection is likewise still needed. Thus this rectangular duality and coloring are exact useful common finite gates, not a universal full partial-width claim.
