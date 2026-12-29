# AOP: exact split obstructions, arbitrary-order terminal formulas, and the odd-rank coupling lemma

Status: mathematical proofs of the stated lemmas, not a proof of the full AOP conjecture. No Lean certification yet. Original three-factor H3 work is not modified.

## 1. Exact AOP state and split

Work over an algebraically closed field of characteristic zero. Write `d_i ≥ 1` for vector-space dimensions, `N = ∏ d_i`, `D = 1 + Σ (d_i − 1)`. The auxiliary AOP state consists of a nonnegative integer `s` of full tangent spaces and nonnegative integers `a_i` of directional fiber spaces in mode `i`. Its affine room is

```
R(d,s,a) = N − s D − Σ a_i d_i ∈ ℤ.
```

The desired dimension is `N − max(R,0)`. For a proper coordinate split of mode `j`, choose `0 < x < d_j`, `0 ≤ t ≤ s`, and `0 ≤ b_i ≤ a_i` for `i ≠ j`. Dimensions in mode j become x and d_j−x. Mark counts become t and s−t. Directional counts in mode j become a_j+s−t and a_j+t; other counts become b_i and a_i−b_i. Put `M_j = ∏_{i≠j} d_i` and `L_j = Σ_{i≠j} (d_i−1)`. The exact left room and right room are

```
R' = x (M_j − s − a_j) − L_j t − Σ_{i≠j} d_i b_i,
R'' = R − R'.
```

Substitution proves these formulas; there is no asymptotic rounding. A split is eligible, or same-sign, exactly when `min(0,R) ≤ R' ≤ max(0,R)`. This is necessary and sufficient for the two child rooms to have the same weak sign as their parent; it is not a necessary condition for nondefectivity. AOP's specialization separates the two ambient blocks truly: specialize the left and right groups of points in the two complementary subspaces of mode j; the full tangents of points in one block give directional fibers in the other block with the displayed counts. The left and right submatrices can simultaneously have their separate generic ranks: their shared pure-point coordinates come from one irreducible parameter space, and the inverse images of the two nonempty open conditions are both nonempty, by coordinate projections. Their rank sum is the parent expected dimension if the children are both expected and same-sign. Each child strictly decreases `Σ (d_i−1)`, so any finite-branching search for eligible trees terminates on a fixed input. Soundness of such a search is distinct from unrestricted coverage.

The same definitions extend to a proper decomposition into m blocks `x_1+⋯+x_m=d_j`, with `t_1+⋯+t_m=s`, `Σ_ℓ b_{iℓ}=a_i` for each `i≠j`, and mode-j directional count `a_j+s−t_ℓ` in block ℓ. The room formula is linear in `(x_ℓ,t_ℓ,b_{iℓ})`. The block rooms add to R. Grouping one block versus the rest creates a legal binary split, so if a same-sign multiway split exists then a same-sign binary split exists on that axis. Likewise a split that starts along successive axes cannot bypass a root with no first same-sign step.

Sources: Abo–Ottaviani–Peterson (AOP), §3, arXiv:math/0607191, https://arxiv.org/pdf/math/0607191 ; Fulvio Gesmundo, Theorem 2.5, Definitions 2.7/3.1, Proposition 3.2, Theorem 3.3, arXiv:1209.1732, https://arxiv.org/pdf/1209.1732 .

## 2. A certified obstruction to global coverage by eligible splits

For a pure root `a=0`, the left-room calculation simplifies to
`d_j R' = xR + L_j(xs−d_jt)`, since `d_j(M_j−s) = R + L_j s`.

**Perfect root.** If `R=0` and `L_j>0`, a proper same-sign split on axis j exists exactly when `gcd(d_j,s)>1`. Indeed, eligibility means `R'=0`, hence `d_jt=xs`; a proper positive x divisible by `d_j/gcd(d_j,s)` exists exactly in that case. Taking the minimal such x, t automatically lies in the permitted interval. If `s>1` and the format is perfect, then `s=N/D` divides N, so some factor d_j shares a prime with s; for k≥3 with all d_i≥2, the root admits some eligible split. This does not prove that every resulting mixed state admits one.

**Room-one root.** If `R=1` and `L_j≥d_j` for all axes, then no proper eligible split exists, binary or multiway. Indeed, eligibility gives `R'∈{0,1}`. The formula gives `L_j | x` if `R'=0` and `L_j | (d_j−x)` if `R'=1`. Both candidate positive integers are < d_j ≤ L_j. This is impossible.

**Infinite mixed-dimensional family.** For any odd prime m≥5, put `q=2^m`. Take two factors of vector dimension 4 and q−6 factors of vector dimension 2. Then k=q−4≥28, `D=q+1`, and `N=2^(q−2)`. Fermat's little theorem yields `m | (q−2)`, as m is odd; also `2 | (q−2)`. Thus `2m | (q−2)`. Because `2^m≡−1 mod(q+1)`, we obtain `N≡1 mod D`. At `s=floor(N/D)`, the exact integer room is 1. Each axis has `L_j=D−d_j≥q−3≥d_j`, so there is no eligible first split. The format is balanced: for a largest axis, d_j=4, M_j=2^(q−4)≥q and L_j=q−3, giving d_j−1=3≤M_j−L_j. It is outside all low-order listed exceptional families. Neither nondefectivity nor defectivity for this family follows from this obstruction. No claim is made that the family is new in the literature or unresolved by every known method.

**Known-positive control family.** For t≥2 take `m=2^t`, `k=2^m`, all d_i=2. As `2m | k`, again `2^k≡1 mod(k+1)`, so the pure floor rank has room 1 and no eligible split. Yet Catalisano–Geramita–Gimigliano, Theorem 4.1 of https://arxiv.org/pdf/0809.1701, proves all these cases nondefective (the only binary exception with at least three factors is k=4,s=3). Thus a checker based on eligible coordinate splits and finitely many format leaves cannot be complete on all k, even on this proven nondefective subfamily. General terminal theorems or a genuinely new geometric step are required; this is not a counterexample to AOP.

## 3. Arbitrary-order leaf theorem near a largest axis

Let W be the tensor product of all but one factor, with `M=dim W` and `L=Σ_{i≠j}(d_i−1)`. The omitted vector factor C has dimension d. Denote by T_y the affine embedded tangent space to the cone of pure tensors of W at any nonzero pure y, so `dim T_y=L+1`.

**Exact rank whenever s≤d.** For s generic pure tensors `y_i⊗z_i` in W⊗C, the z_i are independent, so a GL(C) change places them on the first s standard basis vectors e_i. Put S=span(y_1,...,y_s). A differentiation of the product shows that the span of all full tangent spaces is the direct sum of `S+T_{y_i}` in the first s slices and S in the other d−s slices. Thus its exact affine dimension is
`s min(M,s+L)+(d−s) min(M,s)`.
For the claimed simultaneous dimensions, once y_i is fixed, choose the remaining generic pure vectors one at a time. The pure cone spans W, so its image spans any quotient; we can choose r independent images up to quotient dimension. The desired conditions are nonempty opens, and finitely many nonempty opens in the irreducible parameter space intersect. Terracini then gives projective secant dimension by subtracting 1.

**Surjectivity band.** If `r ≥ d`, `r ≥ M−L`, and `r≤M`, choose generic pure y_i with `S+T_{y_i}=W` for every i, by the same generic argument. Choose nonzero z_i spanning C. The tangent sum contains S⊗C and, modulo it, the images `(W/S)⊗z_i` for all i. Hence the tangent map is surjective. When d≥M this still gives a full case at r=M from the preceding s≤d formula; all larger r inherit fullness. In particular, for a balanced near-boundary format with `d=M−L−h≥1` and h≥0, its expected upper critical integer is
`ceil(Md/(d+L))=M−L−floor(Lh/(M−h))`.
If `h(L+1)<M` this equals M−L, and the upper critical rank is proved nondefective. Lower critical rank is separately covered by the exact s≤d formula when h=0 or h=1; it is not automatic for general h≥2. These formulas apply to any number of factors. They overlap existing unbalanced and near-unbalanced results (AOP Lemma 4.1, Proposition 4.3, Theorem 4.4, and Catalisano–Geramita–Gimigliano, Theorem 2.4, https://arxiv.org/abs/math/0609054); do not assert novelty for the overlap. The proof is stated at the exact tangent matrix level to facilitate Lean.

## 4. Odd-rank P¹ coupling: exact remaining common-point rank obligation

Let Y be any Segre product, W its affine ambient tensor space of dimension M, L=dim Y, C two-dimensional. For s=2t+1 specialize t pure points U in the e0 slice, t pure points V in the e1 slice, and one pure point p at e0+e1. Set
`S=span(U∪V∪{p})`, `A=S+Σ_{u∈U}T_u`, `B=S+Σ_{v∈V}T_v`.
The exact parent tangent span is
`(A⊗e0)+(B⊗e1)+{z⊗(e0+e1):z∈T_p}`.
Indeed, the last-mode directions of every point give S in both slices; the first two groups give their own remaining tangent directions, and the extra point contributes the common-direction diagonal. Thus
`rank_parent = dim A + dim B + rank(T_p/Kp → W/A ⊕ W/B)`
with diagonal projection.

Assume Y has expected affine t-secant dimension `t(L+1)` and `t(L+2)+1≤M`. Then for generic U,V,p each A,B has dimension `t(L+2)+1` by generic pure point independence modulo the appropriate tangents. Let `q=M−t(L+2)−1`. The remaining rank demand is `min(L,2q)`; nominal parent room is `2q−L`. The two restrictions on the same T_p and the shared S must not be treated as independent without proof. Each restriction separately generically has maximal rank if Y's (t+1)-secant has expected dimension (plus the pure-point independence argument), but that still does not imply the combined maximal rank. The criterion is a sufficient witness technique for parent nondefectivity and an exact equivalence for this specialization, not a necessary condition for a generic parent. It gives a precise mixed-sign bridge for transferring common-configuration rank witnesses, differential Horace, or H3-style geometry.

CGG for the binary product treats the odd case by additional special schemes (Lemmas 3.3 onward, Sections 4–5 of arXiv:0809.1701). Its binary hypotheses cannot be discarded to claim the mixed-dimensional lemma's needed maximal rank. Later Lean goal: prove direct-sum/tangent quotient identity and exact critical signs independently of any empirical witness, and prove new geometric kernels transverse on the actual common sample. A local witness or search completeness over finite bounds does not prove the universal AOP target.
