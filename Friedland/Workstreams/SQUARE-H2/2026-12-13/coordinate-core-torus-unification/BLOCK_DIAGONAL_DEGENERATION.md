# Replace the torus leading-coefficient determinant argument by block-diagonal degeneration

Scope: general simplification of the preceding coordinate-core torus lemma, all 25 audited formats, and any other matrix with the same ordered-group hypotheses. No new tensor rank certificate or new H2 branch is claimed. In particular, this avoids a complicated combinatorial determinant expansion in the Lean implementation.

Let S have d rows and N columns indexed by distinct ordered integer weights w_1<...<w_N. Partition the columns into consecutive nonempty groups, each of size d except possibly the last. For group b choose exactly its size of independent rows of S restricted to that group. (For full groups all d rows are used.) Denote the chosen set by R_b; let n be the number of groups, g(c) the group of column c, and W_c=2*w_c.

Consider the original square torus matrix T(t), row indices (b,i) with i in R_b, column indices c, entry S_ic * t^(-b*W_c), for t nonzero. It is obtained by choosing head parameter lambda_b=t^(-2*b).

For each boundary b from 0 to n-2 choose the integer threshold tau_b = max(w in group b)+min(w in group b+1). It lies strictly between the corresponding doubled weights. Set alpha_0=0 and alpha_(b+1)=alpha_b+tau_b. Define
E(b,c)=alpha_b-alpha_(g(c))+(g(c)-b)*W_c.
Then E=0 if b=g(c). If b>g(c), E is the sum of tau_j-W_c for j=g(c),...,b-1. Every term is strictly positive because W_c is no greater than the largest doubled weight in group g(c). If b<g(c), E is the sum of W_c-tau_j for j=b,...,g(c)-1, again strictly positive. Hence E is a nonnegative integer and is zero exactly on its own block.

Define the polynomial matrix P(t) with entry S_ic*t^E(b,c). For nonzero t it is exactly T(t) scaled by invertible row factors t^alpha_b and column factors t^(g(c)*W_c-alpha_(g(c))). These factors can have negative exponents, but only the polynomial P is evaluated at zero. At t=0, the convention t^0=1 gives a block diagonal matrix of the previously certified group minors. It is invertible. Thus det P(t) is a nonzero polynomial (its constant term is already nonzero), and some nonzero complex t has det P(t)!=0. Consequently T(t) is invertible. This establishes the same torus stacking result without computing any determinant coefficient, permutations, high-degree terms, or huge powers.

Formalization can instead use a polynomial family with exponents E: use the existing BoundedGrid.Grid.nonvanishing on X*det P to ensure a nonzero parameter, and SatelliteTriangularTiles.columns_independent at the zero specialization. The sibling PolynomialSpecialization.lean is an isolated, uncompiled candidate for the nonzero-parameter lemma. The exponent inequalities follow from sums of positive integers; the explicit 25-profile arithmetic test below is supplementary, not a replacement for the general argument.

Audit: read the exact profile data from commit 94f7e38a8d4d7e1acdc6557cfcc3e45c34fedfb5, blob 0f4e05ca808cab0a26840831ba07f45af23315e8. Independently constructed all ordered weights and thresholds and checked 173305 group/column exponent instances (4827 zero and 168478 positive), all satisfying E>=0 and E=0 iff b=g(c). Max exponent 200398397; it is a symbolic exponent, never expanded. This does not claim Lean compilation or official acceptance. Preserve earlier leading-term route as backup.
