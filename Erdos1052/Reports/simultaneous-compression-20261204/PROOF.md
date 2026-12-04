# Simultaneous exponent compression and two-source mass cap (2026-12-04)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Original H2 OPEN. Paper theorem, not official submission. Starting ledger blob bbf39435c5eb105f6b4b107fed910e1f316d35c3. Read current source pointer, workflow, verification, active root, aggregate-affine and polynomial-top-packet originals. The latter assumes a common scale with bounded residuals; the present proof constructs a common scale without any commensurability assumption and permits growing residuals. No claim of literature-wide novelty.

## 1. General simultaneous compression theorem
Let beta=2 or 5, gamma the other base. A finite forest of disjoint ordinary-prime trees has root labels p dividing beta^n+1, n>=1, all labels odd primes outside {2,5}, and identities

    p_v+1 = beta^(h_v) gamma^(w_v) product(child labels),

where h_v,w_v are nonnegative integers, h_v+w_v>=1, and sum h_v<=n. The trees need not be paths. Select ANY k vertices (possibly k=0), and set R=sum_unmarked h_v + 3 sum_all w_v. Suppose log_beta(product roots)>=n/t for an integer t>=1. Define Q=32t(k+1), M=Q^k. Then

    n < max(64t M R, 64t(k+1)M^2).                    (1)

There is no restriction on the number of unmarked vertices, number of roots, ratios of selected exponents, or other source. This is an upper bound in terms of residual mass, NOT a proof that R or k is bounded on all exact balances.

## 2. Constructing one common integer scale
Assume both n>=64tMR and n>=64t(k+1)M^2. Partition [0,1)^k into Q^k equal boxes. The M+1 vectors (fractional parts of s*h_i/n), s=0,...,M, give two in the same box, hence 1<=q<=M and integers j_i with |q*h_i/n-j_i|<1/Q. Since 0<=h_i<=n and Q>k, 0<=j_i<=q and sum j_i<=q (the latter follows from sum h_i<=n and sum j_i<q+k/Q; k=0 immediate). Write n=qH+r, 0<=r<q. Set delta_i=h_i-j_i H at marks and j_v=0,delta_v=h_v elsewhere. At marks

    |delta_i| <= n/(q Q)+q,

by q delta_i=q h_i-n j_i+j_i r. Negative deltas are deliberately permitted; rounding all of them to nonnegative would invalidate this argument.

For each tree recursively form a rational-coefficient polynomial f_v(X)=beta^delta_v gamma^w_v X^j_v product(f_child(X))-1. Evaluation at x=beta^H is exactly p_v. Degree is sum j in subtree, leading coefficient positive (constant subtrees evaluate to their actual positive labels). The constant term is an odd integer: at a marked j>0 vertex it is -1, at j=0 it is an even integer multiplier times odd integers minus 1. Thus every coefficient norm is at least 1. Each nonconstant tree polynomial has a positive real root: a deepest j>0 vertex has constant -1 and positive leading coefficient, and a parent of a positive-root child evaluates to -1 there and tends to +infinity. Repeat to its root.

For each tree let E_s=sum max(0,-delta_v), L_s=sum(1+|delta_v|+3w_v). Clearing denominators by P_s=beta^E_s f_s yields an integer polynomial with norm (sum of absolute coefficients) <=beta^L_s. Indeed the recursive subtraction increases the norm by at most factor 2<=beta; multiplication costs max(0,delta_v)+3w_v because gamma<=beta^3; clearing denominators adds E_s. Note E_s<=L_s. Put L=sum L_s, D=sum deg P_s<=q. Number of vertices <=k+R because every unmarked vertex contributes at least 1 to R. Therefore

    L <= 2R+k+kq+k*n/(qQ),
    qL <= 2MR+2kM^2+n/(32t) <= 3n/(32t).

The large-n threshold ensures n/q>=64 and L<=H-3. In detail, H>=n/q-1, L<=3n/(32tq)<=3n/(32q), and (29/32)n/q>=4. This works for both bases and k=0.

## 3. Exact divisibility and determinant upper bound
For each nonconstant P_s all complex roots have modulus <=1+beta^L_s (elementary Cauchy bound, integer leading coefficient nonzero). As H>=L_s+3, any nonconstant integer factor G of P_s satisfies |G(beta^H)|>= (beta^H-1-beta^L_s)^deg G>beta^E_s. If P_s factors into two nonconstant integer polynomials, their values multiply to beta^E_s p_s. Since p_s is a prime distinct from beta, at least one of the two values has absolute value <=beta^E_s, a contradiction. Gauss's lemma thus gives irreducibility over Q up to its constant content. This argument is needed because a denominator-cleared polynomial does not itself have prime value.

Take the SINGLE polynomial T(X)=beta^r X^q+1 for all trees. It is positive on positive reals. Nonconstant P_s has a positive real root, so irreducibility implies Res(P_s,T) is nonzero. The common root beta^H modulo p_s implies p_s divides this integer resultant. By the Sylvester determinant and Hadamard's inequality, q rows of coefficients of P_s have Euclidean norm <=beta^L_s, and deg(P_s) rows of T have norm <=beta^(r+1). Consequently

    log_beta p_s <= q L_s + deg(P_s)(r+1).

For a constant tree polynomial the same bound holds from p_s<=beta^L_s, with degree 0 and q>=1; no resultant needed. Summing over every tree, without bounding their count,

    log_beta(product roots) <= q L + q^2 <= 7n/(64t) < n/t,

contradiction. This proves (1). In contrast to a Cauchy bound on the resultant's individual roots, Hadamard controls qL, not q*D*L. No analytic number-theory theorem is needed. The source p|beta^n+1 and positive-real-root conditions are essential to the nonzero resultant argument; arbitrary polynomials do not satisfy them.

## 4. Actual H2 consequences
From exact E: ordinary supply is unique; both source forests have disjoint descending trees, sum of all dyadic h=a and sum of all five-adic w<=e. Thus section 1 applies to any collection of COMPLETE root trees of either source (and to any union of cyclotomic packets within that source). Use inherited v5(2^a+1)<=2, proven independently earlier by 41/101 sharing 3 when 125 divides the source. Binary root product is (2^a+1)/5^v5 >2^(a-5), hence t=2 is sufficient for a>=10. Five-source root product is (5^e+1)/2>5^(e-1), hence t=2 for e>=2. On either full source, n=a or e respectively, choose any k vertices and R as above. For t=2 let M=(64(k+1))^k. Then

    n < max(128(k+1)M^2,128MR)

also when a<10 or e<2, because constant threshold>=128. For fixed k and R<=C n^theta, C>=0,0<=theta<1, this gives n<max(128(k+1)M^2,(128MC)^(1/(1-theta))) (if C=0 second term 0). Even k moving with k<=c log n/log log n, c<min(1/2,1-theta), implies M<=n^(c+o(1)) and both terms o(n), so such a family is bounded. This is a conditional finiteness theorem with growing k and residual, not an absolute cap on every H2 solution.

For a fixed odd prime divisor l|a, the quotient (2^a+1)/(2^(a/l)+1) has ordinary root mass >2^(2a/3-7); for a>=42 this is >=2^(a/2). Apply the same t=2 cap to just its complete trees. No disjointness is asserted between different quotient forests.

For the largest binary packet Phi_(2a)(2), write a=b*u with u odd. Prior independently derived Mobius normalization and elementary totient estimate give log2 ordinary root product >a/sqrt(2 omega(u)+1)-7. For a>=65536 this exceeds a/[2(bitlength(a)+1)]. To see this, j=floor(log2 a)>=16, sqrt(2 omega(u)+1)<=sqrt(2j+1)<=j+1, and a/(2(j+1))>=7. Hence take t=2(bitlength(a)+1); inequality (1) gives a cap in terms of k and R for this packet ALONE. Fixed k and R=O(a^theta), theta<1, imply both upper-bound terms o(a) since t=O(log a) and M=O_k((log a)^k). No requirement on u/a, odd/even e, or fixed polynomial types. Applies even when the top packet's roots are produced by branching trees with genuinely independent large dyadic exponents.

## 5. Remaining gaps and verification
Bounded X implies bounded e by prior paper estimates. In a hypothetical a->infinity sequence with bounded X, (1) for the binary source forces the dyadic residual outside ANY fixed k vertices to remain a positive linear fraction (depending on k), even if all marked exponents are arbitrarily incommensurate. It does not exclude a diffuse sequence with many vertices or slowly decreasing normalized tail masses. Unbounded X can have linear opposite-base charge; then R itself may be linear or larger and (1) does not close that branch. The number k needed to capture sufficiently much mass with residual sublinear has NOT been bounded unconditionally. Do not count this theorem as a complete H2 proof or an increase in a completion percentage.

Exact regressions: see verify.py and verification.json. Pigeonhole construction on 1000 finite examples, 300 arbitrary branching tree identities with signed deltas, 263 positive-root counts and exact resultants independently checked with integer Bareiss elimination, 6 source-divisibility controls, 6 irreducibility controls at sufficient scale, 296 exact cutoff comparisons. Two full executions agree byte-for-byte. Synthetic tree labels and source-only controls are not actual H2 solutions. No claim that finite tests prove the theorem. Lean module contains arithmetic-only consequences (not the simultaneous approximation, tree or determinant theorem). Local Lean unavailable. Official checker and exact H2 type independently rechecking not performed this turn. Prior polynomial-top-packet and aggregate-affine CI cancelled; primitive radical arithmetic CI success confirmed separately at its exact commit. No role/lease changes or official submission.
