# First-axis coordinate marks and packet degeneration: all 49 small-odd anchors

Scope: SQUARE-H2 only. Mathematical constructions with exact finite-field checks, not Lean kernel validation, not official submission, not the entire H2. The preceding 25 coordinate-core torus profiles remain unchanged. The 24 complementary formats below have all passed a new exact JS modular elimination of the literal derivative rows, the core kernels, the local border and residual ranks, and every packet stack. No failed sample was encountered. The supplied Python reproducer uses the same frozen LCG input seeds (not a probabilistic proof); initial publication records JS arithmetic, not a Python or Lean execution. The old proofs are preserved.

Pinned sources: e7b4d06d0e91b10c878d32375d05e612dc4e064e; ResearchVerification/Friedland/SquareH2/SmallOddAnchorDispatch.lean (exact 49 widths), HeadCoreFactorPort.lean and HeadCoreSupport.lean (actual local/cross restrictions), GenericSquareGrowth.lean (bounded-grid conclusion), ../universal-two-head-cross/PROOF.md, ../coordinate-core-torus-unification/PROOF.md, ../coordinate-core-torus-unification/BLOCK_DIAGONAL_DEGENERATION.md.

## 1. General first-axis packet theorem

Let a>=2, h>=1, q>=1, 0<=k<=a, m=2q+h and r=aq+k. Over C take q private heads of width 2 and a common h-dimensional core in both long spaces. Fix k mixed marks (e_t,y_t,z_t) for 0<=t<k, with arbitrary nonzero long vectors supported on the core; unlike the preceding route k may exceed h. Each head carries a pure points, with their long vectors supported in that head and the common core.

Write a common-core conormal F as the list of h-by-h matrices F_i along the first coordinate. The actual mark arms impose, independently in each slice i,
F_i(y_t,z_t)=0 for every t<k;
if i<k, also F_i(y_i,-)=0 and F_i(-,z_i)=0.
Let K_i denote that kernel. The unmarked slice has codimension <=k. In a marked slice the two sets of h linear equations span at most 2h-1 dimensions (their common radial equation), and that radial equation was already among the k equations. Thus its codimension is <=k+2h-2. In the audited profiles both bounds are attained modulo 1009 by the actual chosen marks; the exact dimensions are n0=h^2-k and n1=h^2-k-2(h-1). The same rank holds over Q after lifting the coefficients, since the upper bounds are universal and the modular minors provide matching lower bounds. Choose kernel bases by pivot elimination; the corresponding rational bases reduce to the modular bases because pivot determinants are units at 1009.

Fix a head template. Form the actual local equation matrix [B|C], with border columns of size 4a(h+1) and common-core variables in K=direct_sum K_i, using every pure first/long arm and every mixed head arm. Assume B is injective. Suppose d rows S are obtained as actual row combinations with zero border part. They act on K, not an independently specified quotient. One may use a pool of such templates S_0,...,S_(L-1), with the SAME fixed mixed marks. Partition the first-axis indices into disjoint packets I_g. Assign l_g heads to packet g with sum l_g<=q, using the first l_g templates from the pool. Require that the stack of the corresponding S_j restricted to direct_sum_(i in I_g) K_i has full column rank. These are exactly the finite hypotheses tested here.

For each assigned head use the invertible first-factor diagonal transformation D_g(t) with diagonal 1 on I_g and t on the complement (t!=0). Its first-factor scaling preserves each mixed mark projectively because that first factor is e_t. Every literal local row of a pure tangent transforms by the tensor diagonal action and inverse scaling of the varied coordinate, and each mixed head row is scaled by a nonzero scalar. Hence the local border remains injective; the residual rows on the same K are S_j D_g(t), where D_g(t) acts by scalar 1 or t on each K_i. This is a true change of actual factors, not a choice of arbitrary Schur rows.

At t=0 the polynomial stack of residual equations is block diagonal by the packets. Each packet has full column rank, so the stack is injective there. Choose a maximal minor; its determinant is a polynomial nonzero at zero. Some nonzero complex t makes it nonzero, giving a joint covered-region witness. The base local rank and packet rank conditions lift from F_1009 using actual pivot elimination over the localization of Z at 1009; denominators in these row operations and kernel bases are prime to 1009. This gives the same chosen row combinations and packet minors after reduction. Thus the polynomial argument works over C regardless of whether a specific nonzero finite-field t works.

For each ordered pair of distinct heads, the universal two-head cross construction proves that its determinant polynomial on the unrestricted independent pure-factor parameter space is nonzero. Fixed mixed marks have no head coordinates. The covered-region nonzero minor and every cross determinant are polynomials on this SAME affine space; their product is nonzero. This yields one complex point satisfying every condition, without requiring the explicit covered witness itself to pass any cross test. HeadCoreSupport then implies zero conormal, hence the literal original tangent span. GenericSquareGrowth.bounded_of_spans converts to the exact bounded integer factors with the original quantifier order. The expected point count is r whenever the arithmetic equality is checked.

## 2. Exact rank and packet checks

The residual count used in the profiles is
d=a*(a-2h-2)+4k = 4r-2am+a(a-2),
N=a*h^2-k*(a+2h-2).
The budget identity q*d-N = r*(a+2m-2)-a*m^2 is exact. It does NOT imply the actual rank conditions automatically, and partition rounding can in general obstruct packing. All listed packets were explicitly checked.

For each profile, generate long mixed factors y,z from the fixed 32-bit LCG seed, then generate independent pure templates sequentially from the same generator. The common-core basis is computed from the actual equations by modular row elimination. The local matrices are computed from actual derivative coefficients, restricted to this basis, then eliminated on the border and on the residual core. A second stack check for each packet gives its exact column count as rank. Integer operations in the JS execution are exact (all intermediates far below 2^53). The audit records all seeds and packet assignments. No external rank oracle is admissible in the eventual Lean proof.

| a | m | h | q | k | d | N | Base templates | Packet checks |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|9|10|4|3|7|19|39|1|3|
|9|12|4|4|6|15|54|1|4|
|9|18|4|7|5|11|69|1|7|
|9|41|5|18|8|5|89|9|3|
|9|217|5|106|7|1|106|18|9|
|11|11|5|3|10|29|85|1|3|
|11|15|5|5|9|25|104|1|5|
|11|17|5|6|8|21|123|3|2|
|11|23|5|9|7|17|142|3|3|
|11|31|5|13|6|13|161|4|6|
|11|60|6|27|10|7|186|7|4|
|11|144|6|69|9|3|207|17|5|
|13|13|5|4|8|45|157|1|4|
|13|15|5|5|7|41|178|1|5|
|13|17|5|6|6|37|199|2|4|
|13|18|6|6|12|35|192|2|4|
|13|20|6|7|11|31|215|5|3|
|13|24|6|9|10|27|238|3|5|
|13|30|6|12|9|23|261|3|6|
|13|36|6|15|8|19|284|12|2|
|13|48|6|21|7|15|307|7|7|
|13|83|7|38|12|9|337|14|4|
|13|153|7|73|11|5|362|21|4|
|13|781|7|387|10|1|387|39|13|

Totals: 853 heads, 176 base local templates, 115 packet checks (largest 228 columns), no individual cross rank checks (174186 ordered pairs in these constructions). The final perfect anchors (9,217) and (13,781) use respectively 18 and 39 base templates instead of 106 and 387 heads, with d=1 and packet matrices no wider than 18 and 39. The two earlier torus/grid routes need not be changed.

The preceding 25 formats plus these 24 are disjoint and equal the exact 49-width list in SmallOddAnchorDispatch. Thus all widths at a=9,11,13 follow mathematically from the two certificate routes and the previously established width-two growth. This is a simplification of existing paper proofs, not the discovery of new nondefective formats. No conclusion for a>=15 or all even axes is claimed.

## 3. Lean integration (not done here)

Reuse one general packet degeneration lemma, generic cross and shared polynomial-open gluing, actual local restrictions, exact bounded-grid conversion. The core-rank arithmetic can use certified modular row elimination. For packet injectivity, the abstract linear algebra proof needs only the previously certified local residual row combinations, their actual packet restrictions, and scaling on the fixed slice decomposition. No large global factor table, high exponents or full stacked row calculation. Preserve the prior 25-profile route; formalize and strictly verify a shared endpoint before replacing any active proofs. Neither this note nor its Python reproducer is an official submission. The remaining exact even and large-odd obligations must still be addressed.