# Loewner–Gale duality for the actual reverse-core pole map, and a family of smaller full squares

Characteristic-zero symbolic proof, pending independent audit. In the reverse projected linear core of two full slices and t extras, the earlier full h-square proof used t multiple h+1. This constructs additional full h-slot squares with t=h+k whenever 2≤k≤h divides h, via exact kernel duality of the genuinely derived scalar-pole map (not an arbitrary matrix-rank heuristic). Core chart dims A=t+2, B=h+1, C=2; S0=h+t+2 and residue k+2 mod h. For example when h is even, k=2 gives residue4 with t=h+2; more generally divisors k produce unbounded residues and smaller core widths. After full square arbitrary h-tail extension applies. No optimal partial widths claimed from this lemma alone.

## 1. Actual reverse-core pole map in convenient coordinates

Use the exact reverse-core split, pair-kernel and two-slice formula previously audited. For full relation width h with t extra labels, each extra's row b^m∈C^h and its normalized B-factor y_m∈C^{h+1}, with physical second coordinate a_m≠0. All the extra scalars approach one common σ≠0 via s_m=σ+ζ λ_m, λ distinct; binary C_m=(σ+ζ λ_m)/a_m. Take valid common-C_i auxiliary limit in two full groups as before, then eliminate h scalar-fiber vars per extra, leaving ht relation vars θ_j∈C^h and h-dimensional targets C^{h+1}/span(y_m). Within this scalar cluster, the sole leading ζ-pole block is the offdiag extra terms. At output m weight of source j≠m is nonzero target scalar times

(C_j−C_m)/(λ_m−λ_j) · (b^m·θ_j) [y_j].

Here the binary bracket from the actual normalized slice difference provides C_j−C_m and a nonzero factor depending only on m,C0,C1. At ζ=0 this difference equals σ(a_m−a_j)/(a_j a_m). Multiply the source and target coordinate blocks by appropriate nonzero a_j, a_m and constants. Therefore maximal pole rank is exactly equivalent to the square linear map

θ ↦ ([Σ_{j≠m} D_mj (b^m·θ_j) y_j] mod y_m)_m,
D_mj=(a_m−a_j)/(λ_m−λ_j).

All a values pairwise distinct nonzero, all λ distinct in the construction below. Changing the common B-coordinate basis applies an invertible map to each quotient, so y_j may be expressed in actual normalized chart coordinates with first coordinate1 and second a_j; the previously derived slope/scalar relation exactly preserved. Core common normalized B-basis marks can be freely chosen independently with their own designated binary coords generic; their regular contributions do not affect this pole determinant.

A successful full rank at this pole gives the actual full reverse-core repair determinant by choosing finite ζ and finite internally distinct core C values, and then genuine extra A motion ε, as previously audited.

## 2. Exact kernel duality

Let c=h+1, t=h+k, k≥2. Let matrix B (t×h) have rows b^m, rank h, and let P (t×k) have rank k with im B=ker(P^T). Write p_j∈C^k for its row vectors, assume every p_j nonzero. Let Y (c×t) have columns y_j, rank c, and Z (t×(k−1)) have independent columns spanning ker Y; denote rows z_j∈C^{k−1}. In particular since first two Y rows are 1 and a=(a_j), we require Σ z_j=Σ a_j z_j=0.

For source θ form matrix X=BΘ with Θ columns θ_j, so X_mj=b^m·θ_j. Its columns lie in ker P^T. Vanishing of output m of the pole map means Σ_{j≠m}D_mj X_mj y_j=α_m y_m for some scalar α_m. The vector with coordinates D_mj X_mj off the own column and −α_m at the own column therefore belongs to ker Y. Write it Z u_m for unique u_m∈C^{k−1}. Thus OFFDIAGONAL entries satisfy the exact relation

X_mj = E_mj (z_j·u_m),   E_mj=(λ_m−λ_j)/(a_m−a_j),   m≠j,

where own diagonal X_jj still unconstrained by the output equation. Applying P^T to each column j gives

Σ_{m≠j} E_mj (z_j·u_m) p_m + X_jj p_j=0.

Since p_j≠0, this is equivalent to the vanishing of the following dual quotient map on u:

u ↦ ([Σ_{m≠j} E_mj (z_j·u_m) p_m] mod p_j)_j.

It is square, with t(k−1) source and target dimensions (each C^k/span p_j). The kernel correspondence is bijective. Indeed any original θ kernel gives the unique u above; conversely a solution u of the dual quotient equations determines offdiagonal X, then unique X_jj to enforce its column constraints. Those constraints give the unique Θ because B is a basis of ker P^T. The constructed offdiagonal plus diagonal α from Z u satisfy original quotient equations. If u=0, offdiagonal X=0 and nonzero p_j kills every own X_jj, so θ=0. This uses real relation kernels, no assumed generic rank. Thus actual maximal rank of the original h-pole map is EXACTLY equivalent to trivial kernel of this smaller dual (k−1)-parameter pole map.

## 3. Construct nonsingular dual when t divisible by k

Assume k divides h, hence t=h+k is divisible by k, and there are at least two groups. Choose P freely with any k row vectors independent (e.g. Vandermonde distinct points), hence rank k and each nonzero. Choose B any basis of ker P^T (all its rows may be taken nonzero; indeed a row identically zero would mean e_j∈im P, impossible because the other rows of P span C^k). Partition labels into groups of exactly k labels. Assign a_j distinct nonzero group means in an auxiliary limit ξ=0 and actual a_j(ξ)=mean_group+ξ μ_j, nonzero distinct slopes within each group. Let λ_j be globally distinct fixed scalars. Construct Z(0) on each group by any complete (k−1)-dimensional circuit of k nonzero vectors summing to zero (standard basis and negative sum), so every k−1 in group independent. Then Σ z_j(0)=0 and Σ a_j(0)z_j(0)=0 because a mean fixed within each group. For finite ξ make exact both constraints as follows: take two labels u,v in different groups, add Δ to z_u and −Δ to z_v, with

Δ=−Σ_j a_j(ξ) z_j(0) / (a_u(ξ)−a_v(ξ)).

This is O(ξ) with regular denominator, keeps Σ z=0, makes Σ a z=0 exact. Each grouped any-(k−1) row minor remains nonzero near ξ=0. In particular rank(Z)=k−1. Since 1 and a are independent and orthogonal to Z, choose the c=t−k+1=h+1 rows of Y as a basis of ker Z^T whose first two rows are exactly all-ones and a. Its columns then actual normalized B-vectors with second coordinate a_j, all nonzero; no assumption of full independent Y columns beyond rank c.

In the dual map scale all output rows by ξ. Within a group, E_mj=(λ_m−λ_j)/(a_m-a_j) has simple pole with nonzero residue; across groups regular. At each target j in a group of k labels, the k−1 other p_m classes form a basis of C^k/span p_j. At each source m, the k−1 outgoing row vectors z_j from its group form a basis of (C^{k−1})^*. Thus each group leading block invertible by exact edge contraction: zero outputs force every nonzero edge scalar times (z_j·u_m)=0 in its independent target direction, then outgoing dual basis forces u_m=0. Therefore the leading dual matrix is block diagonal invertible over all groups. For genuine finite ξ≠0 small enough, all a_j distinct nonzero, both global Z constraints exact, and dual determinant nonzero. At these actual finite values, the exact duality gives full original pole map rank h t. The auxiliary a coalescence is only used to prove nonzero rational determinant, not as a singular physical core chart.

## 4. Consequence for pure reverse-core witnesses

With the constructed fixed normalized y_j, B rows, a_j,λ_j, choose actual extra C_j=(σ+ζ λ_j)/a_j. Choose σ nonzero and generic core scalar coordinates avoiding its limiting products; avoid C_j limits equal to the two group C constants. Then the leading ζ output after the true reverse-core fiber elimination is exactly the full-rank pole map in §1. Finite ζ≠0, finite internally distinct core binary C values near their constants, and finite actual A motion invert the full projected tangent repair as before. This yields genuine full h-slot weighted square in retained coordinates on q0=2h+2+t labels, with physical last factors and actual discarded coordinate pure marks.

Thus whenever k|h and 2≤k≤h, projected core with t=h+k pair slices proves full square at residue S0≡k+2 mod h. Arbitrary common projected h-tail blocks (earlier audited extension for full linear wide core plus arbitrary pair slices) attach thereafter. The construction even permits any t divisible k with integer h=t−k≥k by the same duality, though the stated width reduction is t=h+k. For k not dividing h, the dual pole construction above has incomplete groups and no claim is made. Numerical reconnaissance found rank deficiencies in the unrestricted single-cluster pole ansatz at t=2h+1 and t=h+2 with odd h; these are not used as proofs of failure of general geometry. All complete AOP or partial e-width consequences require their own room/packing checks.