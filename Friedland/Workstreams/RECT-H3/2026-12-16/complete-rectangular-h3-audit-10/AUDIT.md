# Independent audit 10: UPPER47

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (strict 4 <= a <= b < c < (a-1)(b-1)).
Official statement: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3
Reduction https://github.com/lefttosolve2/open-math-agents/pull/186426 merged 2026-12-11; one child still open on 2026-12-16.

Frozen dependencies:
- Integrated PROOF.md and DEPENDENCIES.md: 406860f29b06ae98dba887dbedf753496ea0803d, Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/.
- UPPER47, INTEGER_CONTACT, CONCENTRATION, PROOF, upper47.mjs, upper47.log: fc29f194675232a073a87817aef5ecbf99bffc40, Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/.
- BALANCED_HESSIAN §§3–4: 141001c10a68f0a6627a01fb447b7a6a893048dd, Friedland/Workstreams/RECT-H3/2026-12-16/balanced-hessian-and-third-gap/BALANCED_HESSIAN.md.

## 1. Plateau and projection

Set L=a+b-2, r=ceil(abc/(L+c)), E=ab-r=floor(abL/(L+c)). For E>0, the plateau is (r-1)L/(E+1)<c<=rL/E. In 25<=a<=47, a<=b<4a, c>=2L-5 and E>3b, the last c is min((a-1)(b-1)-1,floor(abL/(3b+1))-L). An ascending-c scan, jumping to min(last,floor(rL/E)), independently enumerates the constant-r plateaux. A surjective linear map on the third factors sends the full literal tangent span at the plateau's highest c to the full span at every smaller c on that plateau. Thus this transfer is a genuine geometric projection, not monotonicity of the contact inequalities.

## 2. Integer contact

With A=a-1, B=b-1, D=c-L, sigma=rL-cE, the actual defect setup has H=dim S, m=dim J_i, w+g=E-H, m+w+j=L, g>0, j>=0. The exact flag gives g(m-delta)<=rm-nu-sigma-(c-w)H, nu>=1. Substituting delta_*=(min(m,B)+K-2-B)_+, K=ceil(E/B), weakens it since delta<=delta_* and g>=0. Rearrangement gives
(c-w-m+delta_*)H<=rm-1-sigma-(m-delta_*)(E-w).
Use w<=L-m, delta_*<=m, positive denominator D+delta_* to obtain H_* and g_* of INTEGER_CONTACT; if the numerator is negative a nonnegative H is already impossible.

For a graph block u, l test planes imply lx(u-B-h+x)<=h(u-h), 0<=h<=u. For fixed h the bracket can be replaced by its positive part without altering the inequality; thus the feasible set shrinks as x increases. The least feasible integer h is nondecreasing in x and exists since u itself satisfies the inequality for x<=B. Exact binary search on the descending part of h²-(u+lx)h+lx(u-B+x) finds it. The remaining a-dk test rows, one per block, maximize the necessary cost by taking the largest increments h(x,u,k+1)-h(x,u,k). The resulting maximal cost remains monotone in x, justifying binary search for the largest feasible intersection dimension.

## 3. Actual balanced graph quotient: independent proof

Let Y=<y0>⊕Y0, dim Y0=B, B<u<=2B. Write W=W0⊕U⊕V with dimensions 2B-u,u-B,u-B. Choose f1 and f2 on Y0, isomorphisms onto W0⊕U and W0⊕V, agreeing on the common W0 source coordinates; both kill y0. Their joint kernel has two rank-one marks e_i⊗y0 and (e1-e2)⊗w for a basis of common W0. These independent products exhaust the kernel by dimension.

For an additional generic B-plane written as the graph of T:W0⊕U→V, use a private row e_j with f_j=T f1, killing y0. The endomorphism f2^{-1}f_j has image in the source copy of U; its restriction there has distinct nonzero eigenvalues generically and the complementary zero eigenspace makes the whole operator diagonalizable. For each eigenvector v with eigenvalue lambda, (e_j-lambda e2)⊗v lies in the kernel. Together with (e1+e_j)⊗y0 these B+1 products have independent private-row projections and exhaust the added kernel. The pure second arm of the latter mark is the graph of T. The first two planes represent any pair in the generic intersection stratum after a quotient basis change. Thus any l>=2 generic test B-planes can be realized with l rows in an actual radial quotient. Distinct row blocks have separate row maps; unused rows are killed by coordinate products. The resulting radial basis has dimension ab-E=r.

On the open base where the radial products are independent and selected arms have dimension B, the quotient is a vector bundle. Relative Grassmannians of H-planes are projective; the conditions dim(S∩U_i)>=x are closed. Their image in this open base is closed, so a generic incidence transfers to the constructed point, where all selected arms retain rank B. In each quotient block the dimensions h_i of intersections sum to at most H; each general B-plane meeting an h_i-plane in dimension >=x costs x(u-B-h_i+x)_+ in Grassmann incidence, or is impossible when x>h_i. This gives the quadratic inequalities above. The different allocations of extra test rows are separate specializations, not independent choices of an unknown S on one fixed configuration.

## 4. Exact compressed product dimension

For a t-plane J in X⊕Y with projection ranks i,j, the two dual projection spaces U,V span J*, intersecting in dimension i+j-t. Decompose J*=I⊕U'⊕V' with I=U∩V. The multiplication U⊗V→Sym²(J*) is injective on U'⊗V', U'⊗I, I⊗V'; on I⊗I its kernel is Λ²I. Hence the exact rank is ij-binomial(i+j-t,2), and this proves the dimension used for the symmetric Hessian product, without a generic independence assumption. A general t-plane in the original m-plane has ranks min(n1,t),min(n2,t) on both projections. The algebraic expression is monotone even when extended to lower bounds i+j<t: increasing i<t changes it by t-i. If l1+l2<m, reduce to x+y=m by monotonicity; the expression on that line is monotone toward the midpoint when one argument is truncated, constant when both are truncated, and concave where neither truncates. Its minimum on the permitted interval occurs at an endpoint. This justifies T_* in INTEGER_CONTACT. The subsequent incidence dimension argument still requires the full DUAL_SUBMERSION and actual-contact inputs.

## 5. Concentration combinatorics and weighted exception lemma

The budget r-sc=(cY+sigma)/L gives at least v=ceil(cY/L) exceptions. Saturating initial owners in each cluster leaves at most one positive list per cluster, total cW, W=s(s-1) even. Pair odd lists and subtract their shared units; then subtract ordinary free units in pairs. The remaining even lengths sum to c(W-2).

Packing lemma: with at most p positive even lists of total pT (T even and positive), a tile of length T can finish the smallest list <T and take the remainder from a largest list >=T. Otherwise fill from a largest list; if there are exactly p lists all must equal T. Each step leaves at most p-1 lists. Inductively each tile uses at most two even pieces. Geometric realizability of those templates is the separate NEGATIVE_BEYOND input.

Hall lemma: in equal bipartite parts of size c, each left vertex forbids at most A right vertices and each right vertex is forbidden by at most B left vertices. If A+B<c, any nonempty subset of size <=c-A has enough neighbors, and a larger subset has all right vertices as neighbors. The matching exists. In CONCENTRATION use A=6K, B=2u+1; at most three recipient clusters plus partners, or two recipients plus bridge, and <=u ordinary template incidences per cluster. The bridge matching uses c-2u>c/2 and <=c/2 bridges.

Weighted exception lemma: after quotienting the owner's two s-dimensional spans, suppose the compatible output of the exceptional arms is fully attained. In bases whose first m0 vectors are the projected exceptions, entries with one exception and one complementary index are independent; cross-evaluations agree and diagonals vanish. A joint annihilator for two owners therefore has testing vectors in each owner's span plus exception spans. By 2s+m0<=min(a,b) the owner spans intersect trivially modulo the exception spans for general labels. Testing vectors thus lie in exception spans alone, modulo the irrelevant self direction. At each off-diagonal exception pair the two coefficients satisfy a 2×2 linear system with determinant the nonzero weight minor, so both vanish. Consequently the weighted sum of the two compatible restriction maps is onto the m0L-dimensional full arm output. This verifies the linear algebra, conditional on the fixed ordinary/radial constraints realizing the compatible spaces. The rectangle and dependent-exterior geometry remain to be audited in full.

## 6. Exact independent checks

C++17, signed integer arithmetic including exact quadratic root search:
- 1,699,694 intervals, 3,108,036 strict triples, 5,448 stripped-tail triples.
- positive 347691, divisible 53126, tail-only 2908, concentration 766540, higher 491688, contact 37694, marked 47.
- Ordered manifest SHA256 049b3ab534b9de87e917f76b491fe0fe3a942ea320ff11fe0b98e4f02259db6d matches frozen source. Marked group heights H (47 rows) are taken from the frozen log, independently dimension/rank-checked; all other columns independently calculated. Not an independent search for H.

Independent Python/Numpy construction and exact C++ elimination modulo 1009:
- 47 marked keys match the scalar output, all width/quotient/mark totals checked.
- 117 ordered systems, 115 nonzero-column and 2 vacuous; 12,456 columns total, peak 432 columns and 4,179 rows, 60,784 equation rows.
- Two systems needed a second configuration; final rank full in all. Seeds 2612161000+17*index+attempt, sorted key order. Reused audit-03 independent rank_fast.cpp, not original Node elimination. Same-group equations use exactly the same radial products. Quotient and private-cell kernel dimensions checked first. Nonzero minors lift to characteristic zero; all actual pair requirements meet by intersecting nonempty opens in one irreducible parameter space.
- Local replay package includes upper47_scalar.cpp, marked.py, manifest.py, rank_fast.cpp, scalar.log, marked.log, manifest.log and SHA256SUMS. The full local AUDIT.md is more detailed.
- File SHA256: upper47_scalar.cpp bfefe7ade0faba7f3bafa7a490cc327d5f270c2f1bf27d788b22388c90d7998a; marked.py 286ae56bcec463dc6233ed9f4423ffb8d8d5b88b69d63962dcebdbcd1c16e6dc; manifest.py 303dc01d15087860217a97f326a9efdf8aeaf9a3e2c68a69eafe4fe45e7e7e87; rank_fast.cpp 94acee87dd4eb4a092c4bcba66ee9d12222f1938e9b010d659013bb91d14d0ff; scalar.log 91415173f17d13b5560ca47530cd0118fb28ef54d2c4c7096af59ac47a90ea85; marked.log 8bc2e17c1e0a0bab8dc45aa5b2b80cb8ca2d56eb1793df684e395a2d98626adf; manifest.log 1969bd209fb9ffef72d1092f25246fd607265aba915aea9aa81834448909fe72.

## 7. Open scope

Full integrated paper remains a complete-domain proof candidate, not an independently certified theorem. The entire UPPER47 scalar selector and all 117 final auxiliary systems have now been independently checked. The actual-contact existence and variation, DUAL_SUBMERSION, selected-count/compressed incidence, dependent exterior and normalized template arguments remain audit targets. The earlier 1547/4304 count refers only to UPPER35/LOWER34 catalogs; do not add these 117 to its denominator (2757 remain). The ledger reports Lean Wave 26 initial carry and 12 named middle-lower keys remaining; no Lean check by this run, no H2 changes, no official submission. No new proof of all dependencies or independent third-party review is claimed.
