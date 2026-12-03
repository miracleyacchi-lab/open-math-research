# Global grid budgets and coupling: a slack-one obstruction and a repair reduction
2026-12-03. Target `Arxiv.0805.3777.isGenericRank_of_le_critical` (complex generic rank). This is a paper-proof record plus finite certificates, not an official Lean proof. The previous local-grid and rectangular-transfer papers in the mounted archives were consulted. No remote read/write was made under the explicit GitHub pause. Literature priority has not been established.

## Definitions
Let A,B,C have dimensions a,b,c≥3. A generic-rank upper bound r follows if the Jacobian of the sum of r decomposable tensors has full row rank at one parameter point. At a triple (x,y,z) its image is A⊗y⊗z + x⊗B⊗z + x⊗y⊗C. Its dimension is at most a+b+c−2. The parameter count gives the matching lower bound when r=ceil(abc/D), D=a+b+c−2. Let σ=rD−abc, 0≤σ<D. In the original critical range c≤(a−1)(b−1), a≤b≤c, we have r>c and r≤ab (indeed D<ab and abc/D<ab). The upper bound needs dense open generic rank, not just a single tensor of rank r. Over C full Jacobian implies dominance; the polynomial image contains a Zariski open set by constructibility. The lower bound excludes rank ≤r−1 on another Zariski open set, proving exact generic rank.

## 1. Exact arithmetic characterization of every block-supported configuration
Split A=⊕ A_i, B=⊕ B_j, C=⊕ C_k into positive-dimensional blocks of dimensions u_i,v_j,w_k. Each point has each of its three factors supported entirely in one block; let n_ijk be the number of points there. Let n^A_i=Σ_jk n_ijk, etc. and n^{BC}_jk=Σ_i n_ijk, etc. At a fixed cell, the local Jacobian is a span of three kinds of arms; its dimension is at most

    L_ijk = u_i n^{BC}_jk + v_j n^{AC}_ik + w_k n^{AB}_ij − 2 n_ijk.

Proof: arms in direction A arise only from points on the A-line at j,k, and contribute at most u_i each, with analogous B,C bounds. Each point located in the cell has its three arms intersecting in its common rank-one vector, so its joint contribution is at most u_i+v_j+w_k−2 instead of u_i+v_j+w_k. This bound holds for each point individually and does not require independent overlaps across points. Zero-factor points satisfy the same bound. The total local upper bounds sum to rD. Thus if the full span is achieved the slack e_ijk=L_ijk−u_i v_j w_k is a nonnegative integer, and Σe=σ. Define plane and line marginals of e similarly.

For fixed partitions, all such integer-budget-feasible configurations are in bijection with nonnegative integer e arrays of sum σ for which the following computed n_ijk are nonnegative integers:

    (b+c−2)n^A_i = u_i(bc−r) + e^A_i, and cyclically;
    (a−2)n^{BC}_jk = a v_j w_k + e^{BC}_jk − v_j n^C_k − w_k n^B_j, and cyclically;
    2n_ijk = u_i n^{BC}_jk + v_j n^{AC}_ik + w_k n^{AB}_ij − u_i v_j w_k − e_ijk.

All denominators are nonzero. Necessity follows by summing the cell equations over the appropriate coordinates. For sufficiency, the computed plane marginals sum to r since Σe=rD−abc. Summing computed BC line marginals over k yields n^B_j by its plane equation and the total r; summing over j yields n^C_k, and likewise for the other pairs. Summing the computed n_ijk over i then recovers n^{BC}_jk by the line equation, and likewise for the other pairs. Hence the computed cell counts have precisely the specified marginals, sum to r, and satisfy the cell equations. Integrality/positivity of cell counts then implies the same for their marginals. This is a characterization of necessary dimension budgets, NOT a sufficient theorem of actual local tangent rank.

For σ=0, the unique possible counts are

    n_ijk = u_i v_j w_k / D = r u_i v_j w_k/(abc).

To see this, substitute into the equations; each of the plane, line and cell steps has a unique solution. In particular no clever uneven counts can bypass integrality of this proportional allocation in the exact perfect case. With a fixed first factor and exactly one point per B×C cell, the equality reads u_i v_j = constant, so every B block has equal width and every C block has equal width. This is a genuine obstruction to generalizing the previous equal-cell grid by changing widths alone, not to arbitrary tensors.

## 2. A uniform three-axis arithmetic reduction of all perfect formats
If σ=0, then r divides abc. Choose g_A=gcd(r,a), g_B=gcd(r/g_A,b), g_C=r/(g_A g_B). Prime valuations show g_C divides c, since after taking gcd with a and b the residual prime exponents cannot exceed those of c. Thus g_A|a, g_B|b, g_C|c, g_A g_B g_C=r. Any allocation of factors with these properties may be used, not only the greedy choice. Write d_A=a/g_A etc. Then d_A d_B d_C=D and g_A d_A+g_B d_B+g_C d_C=D+2.

Use one point in every cell of the corresponding three-axis grid. The local test in any cell is a d_A×d_B×d_C tensor space with g_A A-arms, g_B B-arms, g_C C-arms, exactly one shared actual triple (its own point); all other pairs can be prescribed independently in this local test. If there is a full-rank local witness, every cell has a nonzero maximal-minor polynomial in the global actual point coordinates. Indeed the three lines of points for a cell intersect only in its central point, so each local parameter assignment extends to all the global variables. The product of these finitely many nonzero polynomials over C is nonzero. One simultaneous assignment works for every cell. The full global tangent span is the direct sum of the cell spans because the varying factors can be supported in each cell separately. Thus the global conjecture follows for that format. This extends the previous one-axis-fixed grid to all three axes, but is only a conditional geometric reduction.

### Exact failure at a one-dimensional local factor
Suppose d_A=1, d_B=u, d_C=v, and the local arm counts are g_A=x, g_B=p, g_C=q. The B,C arms span U⊗V_p + U_q⊗V with generic dimensions dim V_p=min(p,v), dim U_q=min(q,u). This follows by taking bases of the respective spans and complements. The shared A-arm already belongs to that sum. Each of the x−1 other A-arms contributes a decomposable matrix in its quotient, and generic such matrices achieve rank min(x−1,(u−dim U_q)(v−dim V_p)); decomposables span the quotient, so coordinate examples and nonzero minors prove this. Consequently the exact generic local rank is

    min(uv, u min(p,v)+v min(q,u)−min(p,v)min(q,u)+x−1).

For a perfect target format with d_A=1, x=a≥3, the exact budget uv=x+pu+qv−2 implies p<v, q<u, because if p≥v or q≥u the RHS strictly exceeds uv. Also pq>1, since r=xpq>c≥a=x in the ordered target, and r>max(a,b,c) remains true after permuting axes. Therefore the exact local corank is pq−1>0. Every factor allocation with any local dimension one fails before perturbation. Even with all dimensions >1, extra geometric dependencies may exist; no generic-rank formula for three-arm gadgets is assumed.

## 3. An infinite family outside the reach of every nontrivial block-supported method
Coarsen all blocks except one axis into a single block; any full original block-supported span would still be full. Along C, take a proper two-block split s,c−s with n,r−n points. Set h=a+b−2, K=ab−r. The two cell slacks are

    e=n h−s K, and σ−e,
    with r h−c K=σ.

Thus the exact arithmetic test for some such split is existence of 0<s<c with (−sK mod h)≤σ (using least nonnegative remainder). Indeed n=ceil(sK/h) attains the least nonnegative first slack; 0≤n≤r because K≥0 and rh≥cK. For σ=1 and c<h, no such s exists. Proof: rh−cK=1 implies gcd(K,h)=1. Since 0<s<c<h, sK is congruent to neither 0 nor −1 mod h, the latter occurring at c. But e must be 0 or 1. Alternatively directly subtract the two equations to get

    s−c e = h(sr−cn),

contradicting 0<s<h for e=0, or 0<c−s<h for e=1. If c is the largest dimension and c<a+b−2, the analogous strict inequality holds along all three axes. Any grid with at least two blocks on any axis can be coarsened into a proper two-block split. Consequently NO nontrivial block-supported configuration can attain the expected rank r for any such balanced slack-one format. This concerns block support of the factors, not the generic rank itself.

There are infinitely many such targets. For every integer k≥2 put

    a=2k+1,
    b=c=N=4k^3−2k^2−2k+3,
    r=4k^4−4k^2+2k+2.

Polynomial expansion gives r(a+2N−2)−aN^2=1. Since D>1 this r is exactly ceil(aN^2/D). Also N−a=2(k−1)(k+1)(2k−1)≥0, and (a−1)(N−1)−N=(4k^2−3)(2k^2−2k+1)>0. Thus all are in the original critical range, a≥5 excludes the exceptional a=3 odd squares, and N<a+N−2. This is an unconditional all-k obstruction to the entire block-supported class, not a Friedland counterexample. For k=2,3,4 the formats are (5,23,23), (7,87,87), (9,219,219), with r=54,296,970. In particular a full proof cannot consist exclusively of a search over all refinements or unequal block widths.

## 4. Minimal-defect arithmetic reduction for EVERY balanced slack-one format
The obstruction admits a useful exact repair setup. For c≥b≥a≥3 with σ=1 and c<h, one has h<2c; choose s=h−c, 0<s<c. Since sK≡1 (mod h), take n=K−r=(sK−1)/h; its complement is r−n. Then

    n h−sK=−1,
    (r−n)h−(c−s)K=2.

These counts are nonnegative and at most r: n=(sK−1)/h≥0 since s≥1 and K≥1 (in fact K≥h in the critical range, because r≤(a−1)(b−1)+1), and n<sK/h<cK/h≤r. For the polynomial family, s=2k−1, n=2k^2−1. More generally take s=m(h−c)<c, m≥1, and n=m(K−r). The slacks are exactly −m and m+1. This removes all integer search for the near-feasible split, but doesn't prove its geometric ranks.

For actual coupling let W⊂A⊗B span the r vectors x_i⊗y_i and N=(A⊗B)/W. Choose W of dimension r; for generic x_i,y_i each D_i⊂N given by the projected matrix tangent has dimension a+b−2=h. Proof of the latter by a nonzero-minor witness for each i: put x_i,y_i first coordinate vectors, choose r−1 other distinct coordinate products entirely in the complementary (a−1)×(b−1) rectangle (r−1≤(a−1)(b−1)), so they do not intersect the matrix tangent at i, apart from its own radial line in W. Multiply nonzero minors over all i and for dim W=r. In the quotient by W⊗C (the full third-axis arms), the remaining tangent map is

    T : ⊕_i D_i → N⊗C, (d_i) ↦ Σ_i d_i⊗z_i.

Its two-block specialization is T1⊕T2. For the minimal-defect split, if T1 has full column rank and T2 has full row rank, left cokernel of T1 has dimension 1 and right kernel of T2 dimension 2. A perturbation of only the z factors of the second group into the first block suffices if its induced map ker(T2)→coker(T1) is nonzero. More generally for m, the target dimension is m under full column rank of T1, and source m+1 under full row rank of T2. This is an exact conditional criterion: T becomes [[T1, εB],[0,T2]] and its rank is full iff B(ker T2) projects surjectively to coker T1. This follows immediately by solving the second component first, then using the free kernel and the image of T1 to solve the first. No independence of artificial transfer coefficients is assumed: B sends (d_i) to Σ d_i⊗δz_i with actual common factors.

In fact the criterion can allow T1 to have additional kernel, by demanding surjectivity onto its actual cokernel, but not if that dimension exceeds dim ker T2. If s=1 and n≤min(a,b), the sum of the n ordinary matrix tangents lies in A'⊗B + A⊗B' with dim A',dim B'≤n, so its dimension ≤n(a+b−n). Its projection to N loses at least n independent radial points for generic factors. Thus rank T1≤nh−n(n−1), giving a deficiency ≥m+n(n−1). In particular the minimal-defect split with s=1,n=2 has at least three missing dimensions, too many for the second-group kernel of dimension two when T2 is full. This explains the concrete failed tests; increasing m to 2 or 3 can help, but no all-m claim is made.

## 5. First- and second-order coupling on the entire perfect grid
The previous three-axis one-point grid reduction does not require the local span to be full if we allow perturbations away from the grid. Use a square gauge-fixed Jacobian M of size abc=rD for a perfect format: at each point retain every A variation and all B,C coordinate variations except one nonzero pivot coordinate in each of B and C. The dropped derivatives are linear combinations because of the shared radial vector. A full-rank gauge-fixed matrix is sufficient even without the pivot assumption after perturbation. At the grid specialization each retained column is supported in one cell. Each cell has exactly D columns and D rows, because the local shared point loses two columns. Perturb the actual three factor vectors linearly in ε. Since every derivative column is bilinear in the other two factors,

    M(ε)=M0+ε M1+ε² M2.

M0 is block diagonal. M1 only connects cells differing in at most one index; M2 only connects cells differing in at most two indices. Proof: the varied coordinate fixes its own block, and at first order only one of the other factors moves out of its original block. All matrices use actual shared triples.

Let d=dim ker M0, R be a basis matrix of the right kernel, L a row basis of the left kernel. Choose pivot columns E and pivot rows F^T of M0 with invertible square A0=F^T M0 E of size rank M0. Let G=E A0^{-1} F^T. The matrices [E,R] and [F^T;L] are invertible: their potential relations reduce under M0 to invertibility of A0, and the remaining kernel bases are independent. The Schur complement of the leading invertible block, in formal power series over the coefficient field, is

    S(ε)=ε C1+ε² C2+O(ε³),
    C1=L M1 R,
    C2=L(M2−M1 G M1)R.

In particular if C1 is invertible the full determinant is nonzero, with valuation d. If rank C1=d−e, use row/column bases L2,R2 of its left/right kernels and apply the same elimination to S/ε. If L2 C2 R2 is invertible then the full determinant is nonzero, with valuation d+e. Proof of valuation: the leading block determinant is a unit in the power-series ring, factoring ε from all d Schur rows gives ε^d; the second Schur complement has leading coefficient L2 C2 R2 in degree 1, yielding ε^e times a unit. Thus the conditions are rigorous sufficient certificates of full generic rank in all dimensions, including cases where every original local cell is defective. M0 inverses and residual matrices can be computed cell by cell. They do not assert that all choices of dimensions have an invertible residual. Further orders can be necessary; a failed sufficient criterion does not imply a polynomial identity of zero.

## 6. Executed evidence and audit
`audit.py` exhausts exact perfect targets 5≤a≤20, a≤b≤40, b≤c≤min(70,(a−1)(b−1)). All 1,464 have factor allocations. 473 have a local full-rank witness (all confirmed by independent `replay.py`); 830 have no factor allocation with all three local dimensions >1 (proved obstruction above); 161 have an allocation with all dimensions >1 but no successful local witness after the two seeds per attempted allocation. The latter is not a proof of generic defect. Early filter in audit.py excludes 203 of the 830, the remaining 627 are classified using the exact one-dimensional theorem afterwards. The rank tests use GF(1009), and the 473 successes are finite certificates, not novelty claims. `arithmetic.py` checked 66,044 targets in its stated range, of which 126 are budget-unsplittable along any axis; 57 are balanced slack-one cases. It also checked 1,000 sample values of the infinite-family identities (the identities were proved symbolically above).

`transfer.py` constructs actual grid points and actual perturbation of all three factors, including gauge-fixed derivatives. 24 tests (12 formats, GF(1009), GF(1013)). First-order full residual rank in 17/24 tests; of the remaining 7, second-order full residual rank in 6/7. The one insufficient first+second-order test, (5,6,18) over GF(1009), has an extra accidental local defect and directly evaluated eps=1 full rank 540/540, so all 24 are valid finite certificates of full generic rank (23 by first or second order, one by direct evaluation). The 5×6×18 example over GF(1013) has residual dimensions 61→19→0, 6×6×20 has 48→24→0 on both fields, 8×12×36 has 256→64→0 on both. `replay.py` independently reconstructs the ordinary unspecialized full Jacobian at eps=1 for six cases including 6×6×20, full row rank for all six. It uses different column generation (Kronecker products), transposed elimination, and includes all original tangent columns rather than the gauge. The first 473 local witnesses are likewise independently reconstructed. A nonzero determinant or minor over a prime field proves that the corresponding integer-polynomial minor is not identically zero over C; second-order formal series proves the same without needing to find a nonzero ε in the finite field itself.

`slack_one.py` constructs quotient matrices T1,T2 using actual common x_i,y_i, checks dim W=r and dim D_i=h, and computes actual z-only coupling matrices. Two extended executions were interrupted by time limit; logs preserved, no success claimed for unexecuted tests. In the second run, 14 tests finished. The four m=1 tests at (5,12,14),(6,8,11) failed (left cokernel dimension 3, right kernel 2), exactly as the structural bound predicts. Both m=2 and m=3 succeeded for both formats in both fields (8 successes). The other two tests at (5,23,23) with m=1 also succeeded, so 10/14 succeeded. An earlier extended run additionally completed one successful GF(1009) test of (6,21,22) via the nonzero coefficient criterion; its second field was interrupted. All ranks are exact modular integer calculations. The original code revision for the first run was updated to test actual perturbation coefficients in the second; its completed log remains as evidence but reproduction defaults to second-run scope.

## 7. Remaining universal obligation and status
We have a complete arithmetic classification of grid budgets and an infinite set of targets for which no block-supported strategy (even arbitrary mixed widths and point counts) can succeed. We have a uniform minimal-defect alternative, exact rank-one coupling criteria, and concrete global first/second-order certificates. We have NOT proved the general rank condition for actual shared-factor residual transfer matrices, nor the required local full rank for the two blocks in all slack-one targets. In particular the all-k polynomial family is not solved by its arithmetic construction; only the k=2 case has been verified here. Nonperfect general targets outside slack one also remain. The core next step is a simultaneous rank theorem for actual transfer maps, not more arithmetic splitting of the unsplittable family. Novelty relative to other researchers or remote ledgers is unverified. The official Lean type is unchanged; the new Lean module only targets scalar budget and arithmetic obstructions, not the tensor geometry. Local Lean/Lake/Elan absent; no compiler/checker/axiom audit success. No GitHub changes, no official submission.

## Sources
- Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777, https://arxiv.org/abs/0805.3777 (published Linear Algebra Appl. 436 (2012), 478–497).
- Exact target and known scope: https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical . The source reports known results for a≤4 and cubic formats; finite checks here not presented as new literature results.
- Prior local research archive `FRIEDLAND_UNIVERSAL_GRID_CELL_20261203.zip`, `PROOF.md` and `PENDING.md`; `FRIEDLAND_RECTANGULAR_DUAL_TRANSFER_20261203.zip`, `PROOF.md`. Prior reported sync SHA d3922b2a00d6943f715eb15547fcce9017a03e35, not remotely reverified in this run.

Independent slack-one replay: `slack_replay.py` constructed the full unprojected Jacobian with all original derivative columns for (5,12,14) and (6,8,11), m=2, both primes. All four full ranks (840/840 and 528/528). See `slack_replay.log`. This confirms that the quotient transfer used actual compatible factors, not independent artificial constraints.
