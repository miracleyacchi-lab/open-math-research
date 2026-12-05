# Marked-slice descent and coupled linear degree caps

2026-12-06 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical` remains OPEN. Start main e1caab2eb0410ff832e47cdd3d62de5a36afa324; ledger 4be2a73d9ceaf4aaad533f07c92787fb3c9e6d80; fixed source value de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read workflow, verification, current ledger, marked-cross-degree-compression (blob 07f090d23f3a83cda56362e7a188d7c97790711a), pure-arm-degree-toll (blob 0c2a60cfce5951fee7c3f8520b1c499f5770d765). The latter's pure_budget.cpp path returned 404; no repeat. The numerical comparison therefore starts from the previous marked-cross compression DP, not the strongest manual degree chain. No full archive or literature-priority audit. M: general paper theorem; conditional minimal-counterexample reduction. C: exact executed arithmetic and finite-field witnesses. Lean P.

## 1. Exact marked-slice projection

Let A,B,C have positive dimensions a,b,c >= 2 over C, t >= max(a,b,c), and take t generic Segre points (x_i,y_i,z_i). W_t is the sum of their affine tangent spaces, delta=abc-dim W_t. Let D_a,D_b,D_c be its common primitive Pluecker degrees in each respective factor group of a single label. For a fixed label i set L_i=x_i tensor B tensor C, and let delta_A be the corank in (A/<x_i>) tensor B tensor C of t-1 generic full tangents and one pure first-axis arm (the pair y_i,z_i). Then

  delta_A = abc-dim(W_t+L_i),
  0 <= delta-delta_A <= min((c-2)min(D_c,b-1), (b-2)min(D_b,c-1)).   (1)

All variables are actual shared factors. The projected tangents for j != i are the full tangents at the projected triples; mark i projects to precisely (A/<x_i>) tensor y_i tensor z_i. Conditional on x_i the other projected first factors are generic, and all other factor variables are independent generic variables. Thus the quotient has exactly the stated generic mixed rank. The left equality is ordinary quotient dimension, and nonnegativity is inclusion.

For the first upper bound choose a basis of B consisting of y_i and b-1 other marked y_j, possible generically as t>=b. The pure arm at (x_i,y_i) is already contained in W_t. Adding the b-1 marked cross arms x_i tensor y_j tensor C spans the same enlargement W_t+L_i. Every positive gain is <=c-2 since both x_i tensor y_j tensor z_i and x_i tensor y_j tensor z_j already belong to W_t. For completeness, the endpoint degree toll follows from the primitive exterior inequality deg M >= deg(M intersect S)+deg(M+S) for a subspace S constant in the chosen variables (see previous marked-cross proof for the primitive UFD argument). Fix all variables except z_i. For a positive gain the intersection with S=x_i tensor y_j tensor C is proper and contains the moving z_i line. If its degree were zero it would be a constant proper subspace of C containing a generic vector, impossible. Hence each positive gain consumes >=1 of the original D_c in z_i. Nonnegative primitive degrees give at most D_c positive gains. There are also at most b-1 arms. Multiplying yields the first bound. Interchange B,C for the second. All statements hold after permuting the three axes.

## 2. Induction bridge, not a universal solution

If the generic rank of the smaller format (a-1,b,c) is already proved and t-1 is at least that rank, the t-1 projected full tangents alone span the smaller ambient by the differential characterization of generic rank. Thus delta_A=0 in (1). In particular, restriction of the conormal to each marked first-axis slice is injective. This couples the degree budgets of two other axes at the SAME actual marked slice. It does not assert that independently compressed subspaces have a common triple intersection.

For a minimal counterexample to Friedland under total dimension, use the known a<=4 cases and assume 5<=a<=b<=c<=(a-1)(b-1). Set d=a+b+c-2, r=ceil(abc/d). The expected ranks after decrementing either of the two nonlargest axes are <=r-1, including the unbalanced formula when the smaller format leaves the critical range.

Proof: write n for the decremented axis and u<=v for the other dimensions; n<=v, u>=5. The difference of the two continuous expected ranks is uv(u+v-2)/(d(d-1)). Since d<=u+2v-2 and

 uv(u+v-2)-(u+2v-2)(u+2v-3)
 = (u-4)v(v+u-2)+2v-(u-2)(u-3) > 0,

using v>=u>=5, the difference exceeds 1, hence the ceilings differ by at least 1. In the unbalanced smaller case its known rank is at most c, whereas d<=ab-1 gives r>=c+1. The smaller minimum dimension is >=4 and is not the odd 3-slice exception. Thus the minimality hypothesis and known unbalanced cases suffice. At r both marked first-axis and second-axis slices fill the quotient. Applying (1) twice gives the necessary condition

  delta <= min((a-2)min(D_a,c-1), (b-2)min(D_b,c-1), (c-2)min(D_c,a-1)).   (2)

In particular D_n >= ceil(delta/(n-2)) for every axis n. This is a linear (rather than quadratic) cap on the hypothetical corank in terms of the primitive degrees. The same test applies at each prefix m when a smaller-format rank is known and m-1 reaches it. Neither (1) nor (2) assumes maximal noncommutative rank. (2) is conditional on the minimal-counterexample hypothesis; it cannot certify an isolated arbitrary format without establishing the smaller prerequisites. Surviving integer histories are not actual geometric defects.

## 3. Executed arithmetic and independent witnesses

The previous marked-cross audit.cpp is the baseline. The new audit.cpp has three modes: 3 reproduces its cross-compression bounds, 4 applies (1) wherever all smaller cases would be available (minimal-counterexample diagnostic), 5 applies it only to known smaller cases (minimum dimension <=4, equal cube, critical boundary or unbalanced) and already certified earlier smaller sorted triples. Shrinking and sorting strictly reduces total dimension and lexicographic order, so the latter is a noncircular forward induction. Its arithmetic certificates depend on prior paper curvature, Hessian, primitive degree, congruence, and rounded arm inequalities; these are not independently re-proved here. The new theorem (1) is independent of the state-chain assumptions. The least allowable degree is increased by residue steps until all applicable caps hold; monotonicity of the cap makes this safe. All surviving true defective histories remain in the relaxed DP.

Executed g++ -O3 -std=c++17 audit.cpp -o audit && ./audit 12 18 40. 2199 nonboundary formats,35 skipped because previous DP's degree premise fails. Baseline 60 zero caps,sum274570; all-smaller conditional mode 88 zero caps (+28),1943 improved,sum121930; noncircular descent mode 64 zero caps (+4),303 improved,sum262069. The 28 conditional zeros are exclusions of a minimal counterexample only; not 28 new unconditional proofs. Baseline is not the strongest all-method comparison. Preliminary mode4 without basis-size refinement had 85 zero caps and sum130860; superseded. Four descent-mode additional zero caps: (5,7,8),(5,7,12),(5,9,17),(9,12,35).

Executed verify.py with exact integer modular arithmetic: 42636 formats checking the nonlargest decrement inequality, 120 marked-slice quotient comparisons and two actual star constructions per comparison, 90 positive gains, 30 positive-corank cases saturated by the slice, 6 independent bit-plane elimination comparisons. Direct full original tangent rank certificates for the four descent zeros: GF(3), random.Random seed 61206 in each, dimensions/ranks 280/280,420/420,765/765,3780/3780. Twelve GF(2) attempts were deficient; explicitly logged, not counted as defects or successes. GF(3) full rank lifts via a nonzero integer minor to characteristic zero; dimension count gives the expected generic rank. These may be known cases, not a novelty claim. No finite test is used as a universal proof. Local Lean/lake absent; arithmetic helper only, not geometric formalization. No official checker/submission or old-repository writes.

## 4. Remaining obligations

Use the coupled linear cap in the stronger degree-state and repeated-pure-arm budget chain, then prove that every putative minimal counterexample is excluded, or find a different general geometric construction. This run does not prove the latter. In particular, full first pure gains and small positive coranks may survive. Do not extrapolate the finite scan.

References: Friedland https://arxiv.org/abs/0805.3777 (Conjecture 5.1); Formal Conjectures https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ (known small-first-axis, cube, boundary and unbalanced cases; exact target); https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical .
