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


## 5. Invariant stationary tangent intersections and upper-to-floor transfer

Let X be the pure-tensor cone in an irreducible module for the product group of the factor general linear groups, over C. Write F_i for its generic affine i-tangent span rank, D for the tangent dimension, and g for the first index with F_g=N. Let δ_i=D−(F_i−F_{i−1}). Equivalently, δ_i is the generic intersection dimension of the span of i−1 tangent spaces with a new tangent space. Blomenhofer–Casarotti, Lemma 3.2 of https://arxiv.org/pdf/2312.12335, shows that a positive stationary value of this intersection before filling is impossible: its corresponding nonzero apex is invariant and, by irreducibility, the whole ambient space. Therefore, if δ_r≥1 and r≤g, then δ_i≥i−r+1 for r≤i≤g. Since Σ_{i=1}^g δ_i=gD−N, we get

```
(g−r+1)(g−r+2)/2 ≤ gD−N.
```

In particular, if full rank is settled at `g=ceil(N/D)` and `gD−N≤2`, all ranks satisfy the expected dimension. Indeed a failure at any r<g would demand at least 3 lost columns. The formula is also a more general constraint on how close the first subabundant defect can be to the established full rank. Without a full rank theorem, even a short interval from invariant nondefectivity is not eliminated.

**Multiple-block terminal.** In notation of §3, if s=d t and the t-secant of Y (the Segre product in W) has its expected affine dimension `min(M,t(L+1))`, place t points in each of d last-axis basis slices. In every slice the t full tangents of that slice plus (d−1)t independently generic simple points from the other slices span `min(M,t(L+d))`, by the same nondegeneracy and simultaneous-open argument. Summing gives exactly `min(d M,s(L+d))`. A sufficient imported premise valid over C is `t≤M/(L+1)−(L+1)`, by Corollary 3.5 of the same paper (G=product of factor general linear groups, W irreducible). A perfect expected rank which is a multiple of d therefore closes the entire format if that lower-order secant is nondefective. If s is the expected ceil, the previous excess≤2 bridge gives all ranks as well.

**An infinite mixed family with all ranks proved.** For every integer q≥9, q≡1 mod 4, consider vector format (2,q,…,q), with q+1 copies of q. For Y the q+1 q factors, let `M=q^(q+1)`. The affine tangent dimensions are D_Y=q² and D_X=q²+1. Since q+1≡2 mod 4, reduction modulo D_X gives `M≡−1`. Put `t=(M+1)/(q²+1)`; the expected upper rank is g=2t with excess 2. Indeed `2M=2t D_X−2` and D_X>2. Moreover
`M/q²−t=(M−q²)/(q²(q²+1))≥q²`,
since `M≥q^10>q⁶+q⁴+q²`. Corollary 3.5 therefore supplies the expected Y rank at t, the multiple-block lemma fills X at g, and the above excess bridge closes all smaller ranks. This is a rigorous sufficient family, not a claim of bibliographic novelty.

**Mixed safe leaves.** For a directional auxiliary AOP state, use disjoint parameter components of fiber ranks `D,d_1,…,d_k`: the full pure tangent bundle, and in mode i the bundle with fiber `V_i⊗_{j≠i} Ky_j` parameterized by the other projective factors. These are G-invariant embedded bundles in the irreducible G-module W, with the required irreducible parameter components. Order fiber ranks `b_1≥⋯≥b_{k+1}` and corresponding multiplicities `c_j` (including s for the first tangent rank). For every prefix ℓ, the arithmetic condition `Σ_{j≤ℓ} c_j b_j + b_1(b_ℓ−1)<N` is sufficient for a subabundant state to have its expected dimension by Blomenhofer–Casarotti, Theorem 3.3, https://arxiv.org/pdf/2509.10443 . This is a usable proven terminal outside the near-zero room, not a solution to the critical band.

## 6. Coordinate packing limit and a concrete repaired mixed-sign case

The basis tensor at a coordinate word has tangent space spanned by the basis tensors in the Hamming ball of radius one around that word. This immediate coordinate formula, in the equal-alphabet case, is also Draisma, Proposition 6.2/Example 6.3, https://arxiv.org/pdf/math/0605345 . In any format, a coordinate-only configuration witnessing the subabundant expected rank must have pairwise disjoint balls. Cutting any one factor into two nonempty alphabet blocks then gives expected column count at most capacity on each side: for a center in the side, the full within-block tangent contributes there, and for a center on the other side, only its directional fibers, exactly the AOP counts. Thus a coordinate-only subabundant witness would give a first eligible split on every axis. The room-one infinite families in §2 cannot have such witnesses. Similarly a coordinate-only filling witness must cover every coordinate, so on each side nominal counts are at least capacity, again yielding an eligible split. Neither condition is necessary for a general tangent witness.

For X with vector dimensions (2,2,2,2,3) and s=7, N=48, D=7, R=−1. A size-2 axis has only the 1:1 split, and left room is `17−5t`, never 0 or −1. A size-3 axis can use 1:2, with left room `9−4t`, also never 0 or −1; the reversed split is equivalent. Therefore there is no eligible split. However, the exact integer witness in the companion `AOP-AllFactors-LowRank-Certificates.py` uses 3 points at each mark e0/e1, one at e0+e1, and two non-coordinate directions among the first three points. It has a 48×48 Jacobian minor of determinant −1, verified by exact Bareiss elimination, not just modular rank. Its first six points supply the first 42 independent chosen columns, which have full subabundant rank 42. Thus the format closes at all ranks, and the specialization itself realizes the true common-site coupling in §4 (the diagonal projection has rank 4 from the 42 base rank plus the two last-axis directions and full parent rank). This is an explicit repair, not a universal odd-rank coupling theorem.

## 7. Uniform all orders k≥5 at rank ≤9 (with tiny exact seeds)

**Subabundant extension principle.** If a format has an independent family of s full tangent spaces of expected affine dimension sD, increasing one vector dimension by one preserves subabundant independence at s. Embed the original tensor factors and add one extra basis vector in that mode. For the same s points, old tangent spaces remain in the old ambient summand, while the extra directions are the s omitted-mode pure vectors in the new summand. These s omitted-mode vectors are generically linearly independent: the omitted-mode tensor dimension is N/d_j≥N/D≥s, their pure cone spans it, and hence the desired independence is a nonempty open condition. Intersect it with the old independent tangent open condition on the same irreducible base space. Consequently the new rank is exactly s(D+1). Increasing a dimension from 1 to 2 yields the addition of a nontrivial factor; allowing dimension-1 entries is harmless. The statement can also be recovered from AOP Propositions 3.11–3.12.

**The (2,2,2,2,4) perfect case.** In the syndrome space F₂³, fix a 2-dimensional subspace U. Use the four lines outside U and U as the five alphabets, of sizes (2,2,2,2,4). Each nonzero syndrome lies in exactly one alphabet's nonzero subset. The summation map from the Cartesian product of these subspaces to F₂³ is onto, with kernel of size 64/8=8. Given a word of nonzero syndrome, changing the unique corresponding coordinate by that syndrome gives zero; a zero-syndrome word needs no change. Therefore the radius-1 balls around the eight kernel words partition the 64 words. Coordinate tangent spaces prove perfect rank 8, hence full classification for this format. This mixed construction is a direct variant of known Hamming-code constructions; global bibliographic novelty is not claimed.

**All k≥6.** The binary format k=6 has independent tangent spaces at rank 9 by Catalisano–Geramita–Gimigliano, Theorem 4.1, since 9·7=63≤64. The subabundant extension principle, followed by deleting some of the points if needed, proves all k≥6 at all ranks s≤9.

**k=5.** Sort the vector dimensions, each at least 2. If at least two dimensions are ≥3, the format dominates (2,2,2,3,3), which is perfect at rank 9, certified by an exact minor in the companion. Extension and deletion prove all s≤9 in this case. If no or only one dimension exceeds 2, the format is (2,2,2,2,d) with d≥2. At d=2 use CGG. At d=3 use §6; at d=4 use the perfect packing above. At d=5, the companion exact minor proves filling at s=9. The expected ceil indeed equals 9 and the excess is 1, because N=80 and D=9; §5 proves all other ranks. At d=6 the companion exact minor proves independent tangent spaces of rank 90 at s=9, and subabundant extension covers all d≥6. This proves the all-k≥5 low-rank sector. Prior AOP Theorem 4.5–4.13 covers the low ranks and §6 discussed numerical ranks through 8; the statements here are an exact reproducible small-seed derivation, not a claim to have verified prior unpublished computations or to be the first in any overlapping range. No conclusion for all higher ranks follows.
