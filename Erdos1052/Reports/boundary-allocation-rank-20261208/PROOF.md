# Boundary allocation rigidity for exact polynomial cuts (2026-12-08 JST)

Status M/C/O. Paper proofs and exact finite algebraic regressions; literal H2 remains open. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, exact target blob b9ea54b770ec502f2dc5884bfa3e4178546b9985, both e parities and all filters retained. Start main 042f31c8f89d9b3c4906a3b42063079875451b36, ledger 2cd4d88e4257d3e75eda1e3eb1f100dfbd5ab2c3 (1466580 characters). Full ledger fetched and targeted historical searches performed; read gcd-lifting-polynomial-cuts proof bcb8b60e18d8e3bbd3b186cbd1e9fb98d0940725 and its verification, exact target, FIXED_E 81061e1fe11597f7513e3deaf97919dbba710276, prior literature audit 140db5f45620d39012c9a2317920b06208f47f2c, and compared protected cuts, adjacent-cluster rank, marked norms, fixed-transfer, source-order, and pure-path records. Not an independent reproof of the entire archive or a worldwide priority claim. Public problem index https://www.erdosproblems.com/1052 still OPEN. Fresh indexed primary excerpts Subbarao-Warren 1966 DOI10.4153/CMB-1966-018-4 and Graham 1989 https://www.fq.math.ca/Scanned/27-5/graham.pdf consulted; prior literature audit retained, not every paper freshly reread. New rank argument is elementary. Terminal-fork argument depends on the previously proved specialization of the p-adic Subspace Theorem (power-square lemma); no new claim of effective thresholds for that part.

## 1. Actual cut identities and general algebraic setting

Write exact E:
(2^a+1)(5^e+1) prod_(p in ordinary Pset)(p+1)=2^(a+1)5^e prod_(p in Pset)p.
a,e positive, ordinary primes distinct outside {2,5}. Unique ordinary supply implies two complete disjoint source forests. Let beta=2 or 5, gamma=7-beta, x=beta^g, g>=1. Select a genuine source factor Q(x)>0, its complete forest D, downward-closed low set A and nonempty high complement U. Put r=|U|. High roots are actual true roots of D. Let C=gamma^c times the product of original true roots in A, where c is the direct gamma exponent in Q(x). For v in U let A_v be the product of its children in A and m_v=beta^h_v gamma^w_v A_v, h_v=v_beta(p_v+1), w_v=v_gamma(p_v+1). Then
p_v=m_v prod_(children in U) p_child-1,
Q(x)=C prod_(high roots)p_v,
L=Q(x)F(U)=C prod_(v in U)m_v.
Here F(U)=prod(1+1/p_v). By unique ordinary supply gcd(Q(x),L)=C; the ordinary part of L is squarefree, namely the product T(A) of low boundary vertices. The A_v and ordinary part of C are pairwise coprime. All these identities are inherited, including the exact gcd extraction in the preceding report. The main new result concerns exact polynomial matching L=P(x), not the existence of that match.

The following two effective algebraic theorems also apply to arbitrary finite rooted forests of positive REAL labels at the given tuple, provided the displayed recursion and source identities hold, with C positive integer, m_v positive, h_v nonnegative integers, and the indicated frozen coefficients. Let fixed (or instance-dependent) P,Q in Z[X] satisfy P(0)=0, Q(0)>0, Q(t)>0 for every real t>0. Here Q is not required monic for the general algebraic lemma. The actual primitive-packet case has Q=Phi_(2K), K odd, and P a proper leading truncation; Q positive on (0,infty), constant1. A bound independent of degree below means no degree in the determinant constant, not independence of coefficient norms.

## 2. One exceptional boundary allocation: effective bound

Choose ANY row star in U. For every other row v let b_v=gamma^w_v A_v >=1, B=prod_(v!=star)b_v. Freeze their numerical values. Introduce y_v=beta^h_v for v!=star and z=beta^g. Let R(m_1,...,m_r) be the root product polynomial given by the recursion f_v=m_v prod f_child-1, each m_v an independent variable. Unique parentage implies multiaffinity, and ||R||_1<=2^r by induction over the forest (all subtree polynomial norms>=1). Separate
R=R_0 + m_star R_1.
Substitute the other multipliers b_v y_v, and write Y=B prod_(v!=star)y_v. Then the eliminated exceptional multiplier is m_star=P(z)/(C Y). The exact equation is the integer polynomial
A(z,y)=C Y R_0(b y)+P(z)R_1(b y)-Y Q(z)=0.
Here ||R_0(b y)||_1+||R_1(b y)||_1<=2^r B. Consequently
||A||_1 <= B^2 [2^r(C+||P||_1)+||Q||_1].
Define
J=1+ceil(log_beta(B^2[2^r(C+||P||_1)+||Q||_1])).
Every y_v has degree at most2; no bound on the degree in z is required.

**Theorem A:** for EVERY actual identity in this setup,
g <= 2^(r-1) r^(r/2) J.     (1)

Proof. At actual exponent vector u=(g,h_v for v!=star), sort the monomial terms by their exponent alpha dot u and split at adjacent gaps >=J. Every block sums exactly zero: the lowest block absolute sum is less than beta^(largest exponent+J), while all later terms are divisible by this integer; iterate. This is the inherited adjacent-cluster mechanism. For adjacent terms in each block record exponent difference row alpha_next-alpha_prev; its RHS dot u is in [0,J-1]. Differences in the y columns are in [-2,2].

We do NOT need the matrix to have full rank. We show its kernel has ZERO first coordinate. Otherwise choose a rational kernel vector with nonzero z-slope, clear denominators, reverse its sign to obtain integral slopes d_z>0. Deform z(t)=x t^d_z and y_v(t)=beta^h_v t^d_v for all t>0. Within each zero cluster all monomial slopes coincide, so A(z(t),y(t)) is identically zero. Use m_v(t)=b_v y_v(t) and m_star(t)=P(z(t))/(C Y(t)). These are continuous real functions on t>0 (Y(t)>0), even if some slope is negative or P changes sign. Define all labels f_v(t) recursively. At t=1 they are the actual positive labels, and the exact source identity Q(z(t))=C prod_roots f_v(t) holds for all t>0. No label can have a zero in (0,1]: if a nonroot label vanishes at t0<1, the parent label is -1 there and positive at1; by the intermediate value theorem it has a zero between t0 and1. Iterate to a true high root. A root zero contradicts Q(z(t))>0. Thus all labels stay positive on (0,1]. The telescope for real positive labels now gives
P(z(t))/Q(z(t))=prod_(v in U)(1+1/f_v(t))>1.
But z(t)->0 as t->0+, P(0)=0, Q(0)>0. Contradiction. This argument uses neither full rank nor positivity of the multipliers before proving positivity of labels.

Since every kernel vector has first coordinate zero, the first column is not in the span of the other columns. Let k be matrix rank (1<=k<=r). Choose k independent columns including the first and k independent rows on those columns, forming an invertible integer matrix. Solving with all other coordinates zero gives a vector with the same first coordinate g as the actual solution: the full system is consistent, chosen columns span it, and their restriction to the selected rows is injective. By Cramer's rule the denominator is a nonzero integer of magnitude>=1; the numerator replaces the first, potentially large-degree, column by RHS entries <J. Hadamard applied to its columns gives g<=J 2^(k-1) k^(k/2)<=J 2^(r-1) r^(r/2). This proves (1). The potentially unbounded coefficients in the first matrix column are not included in the numerator bound. In particular the proof also covers an empty-polynomial identity: it would have a free first coordinate and hence contradict positivity.

## 3. Quantitative nonconcentration for actual leading truncations

Assume fixed P,Q coprime over Q[X]. For actual cut match P(x)=L, C=gcd(P(x),Q(x)) divides a fixed positive Bezout integer D0, so C<=D0. For primitive Q and a proper same-degree monic leading truncation P, irreducibility and P!=Q give this coprimality. Suppose r<=R, R>=1, and total high cross charge sum w_v <= W0. For five-source orientation these hypotheses both follow from a uniform bound v2(P(5^g))<=W0 because every high row has w_v>=1 (for binary fixed-e, cross charge bounded by X but r need not be bounded). Define
K_R=2^(R-1) R^(R/2),
L_R=2^R(D0+||P||_1)+||Q||_1.
The integer J in (1) satisfies J<=2 log_beta B+log_beta L_R+2. Hence for EVERY row star,
log_beta prod_(v!=star) A_v >= g/(2 K_R)-W0 log_beta gamma-(log_beta L_R)/2-1.    (2)

For R>=2, order the boundary products by decreasing size A_(1)>=A_(2)>=... . With star the largest one, the remaining product is <=A_(2)^(R-1) (padding with1 if necessary). Thus for sufficiently large g there must be at least two high rows, and
log_beta A_(2) >= [g/(2 K_R)-W0 log_beta gamma-(log_beta L_R)/2-1]/(R-1).    (3)
This is exponential growth of TWO DISTINCT boundary-row products, not merely a large total frontier. It does NOT assert that an individual prime in each product is exponential. No upper bound on the leaf count or branching of the LOW forest, ordinary boundary labels or own heights assumed. If r=1 or if all but one A_v have subexponential product, exact matching is impossible along g->infinity. If the ordinary part of P(x) is one prime times a subexponential cofactor, then all but one A_v have subexponential product (even if the large prime lies in C); impossible under fixed R,W0. The fixed-e arbitrary-r branch is not settled.

## 4. Simultaneous polynomial boundary allocation (stronger structural restriction)

Allow ALL r multipliers to be of form
m_v=(u_v/v_v) G_v(x) beta^h_v,
where u_v,v_v positive integers, G_v integer polynomials, and multipliers at actual point positive. Distinguish v_v (integer denominator) from a vertex label v. No positivity of G_v(X) for other positive X is assumed. Write
D=prod v_v,
M=prod max(v_v,u_v||G_v||_1).
All G_v nonzero. Put J=1+ceil(log_beta(M[2^r C+||Q||_1+||P||_1])).
Use variables z and y_v (all r). The two integer polynomials are
D[C R((u_v/v_v)G_v(z)y_v)-Q(z)]
and
D[C prod((u_v/v_v)G_v(z)y_v)-P(z)].
Both norms <beta^J. Indeed the cleared forest polynomial has norm<=2^r M by the same recursive induction (denominator of each subtree the product of its v_v's); product polynomial norm<=M. Both are multiaffine in all y_v. Combine the adjacent zero-cluster rows from BOTH equations. A kernel vector with nonzero z slope gives both identities for all t>0; all m_v(t) continuous even if G_v has positive zeros. As before, any label zero propagates to a root zero, impossible since Q>0. Then telescope forces P/Q>1 as z->0, contradiction. First column independent of others; Cramer/Hadamard replacing that column gives

**Theorem B: g <= (r+1)^((r+1)/2) J.**   (4)

Unlike the preceding full-rank method, only the z coordinate needs to be rigid; the argument does not assert uniqueness of all high row heights. In particular fixed r,C,P,Q,G_v and rational coefficients u_v/v_v of logarithmic height o(g) imply no divergent matching sequence. This remains true with C=exp(o(g)).

For fixed primitive Q and fixed P leading truncation with coprime Q, assume bounded r and total cross charge as in Section3. Factor
P(X)=c X^j prod_l F_l(X)^m_l
with c nonzero rational constant (clear contents), primitive distinct nonconstant irreducible integer F_l of positive leading coefficient and F_l(0)!=0. Along a divergent matching sequence, each F_l(x) has bounded beta valuation (eventually v_beta(F_l(0))), bounded gamma valuation (as integer factors of P after content clearance), and absolute value asymptotic to its leading monomial. Hence for large x it has ordinary prime factors. Since the ordinary part of P(x) is squarefree, all multiplicities m_l=1, and ordinary factors from distinct F_l evaluations are disjoint. This gives an additional squarefactor exclusion for any fixed candidate P with repeated nonmonomial factors (under bounded cross valuation; the prior o(g) gamma-adic lemma also suffices).

After passing to subsequences with r and high topology fixed, define A_(v,l) as the product of ordinary primes in A_v dividing F_l(x). The product over all rows equals the ordinary part of F_l(x) up to the bounded ordinary factor in C. Suppose EVERY irreducible factor l has a row v(l) containing all but a subexponential part of its value:
log_beta(F_l(x)/A_(v(l),l))=o(g).
All values positive eventually. Thin to fixed assignments (finite choices). Then for each v the cofactor b_v=gamma^w_v A_v equals
lambda_v(g) prod_(l:v(l)=v)F_l(x)
with lambda_v positive rational of logarithmic height o(g): numerator consists of the omitted/other-row portions and bounded smooth/content factors, denominator consists of the unassigned portions of the assigned evaluations; each is exp(o(g)), with finitely many l. Use Theorem B with G_v the displayed fixed product, u_v/v_v=lambda_v, C bounded. Its J=o(g) contradicts (4).

**Corollary:** along any divergent sequence of matches with bounded r and bounded cross charge, some fixed irreducible nonmonomial factor F_l of P must split its ordinary prime mass between at least two distinct high rows with positive exponential scales on a subsequence. In fact for fixed P,Q,R,W0 the total log height of the residual ratios in the best assignment cannot be o(g), and a compactness/subsequence argument gives an epsilon>0 and threshold such that some factor has nonlargest-row ordinary mass >=beta^(epsilon g) at every sufficiently large matching point. To justify the uniform statement, if no epsilon existed choose matches g_j>=j with every factor's nonlargest mass ratio log/g <1/j, thin finitely many shapes/assignments, and apply the previous contradiction. The largest row then has at least as much mass, and there are at most R rows. No effectivity of this last uniform formulation is needed, although (4) gives explicit constants once P,Q,R,W0 are fixed. This condition is strictly an allocation restriction on arithmetic factors of F_l(x), not a statement that F_l(x) is irreducible as an integer. If each irreducible polynomial value consists of one ordinary prime times a bounded/subexponential factor, the entire match is impossible. General factor values can split, so no all-truncation theorem.

## 5. Terminal two-child fork excluded (inherited power-square lemma)

This is a separate extension of the preceding single-high-path theorem. Assume fixed P,Q as above, coprime, actual matches infinitely often g->infty. Suppose U has one high true root, a possibly empty unary trunk leading to a single fork, and exactly TWO terminal high children at the fork (no further high descendants); total trunk length bounded. Low attachments arbitrary; no cross-charge cap. Pass to fixed trunk length k>=1 including fork and fixed C (bounded by Bezout). The single high root is f1(x)=Q(x)/C. Inherited value-gcd lemma: for fixed rational polynomials f,p with integral evaluations, gcd(f(x),p(x)) is one of finitely many rational polynomial values (fixed gcd polynomial times bounded rational constants), by cleared Bezout. The exact row gcd identity in the prior gcd-lifting report gives m_i=gcd(P(x),f_i(x)+1). Thin along the finite trunk to fixed rational polynomials m_i(X) dividing f_i+1 in Q[X]. Before the fork f_(i+1)=(f_i+1)/m_i; at the fork G=(f_k+1)/m_k is the product of its two high child labels q1,q2. Every f_i,m_i,G positive on real X>0: f1 positive, f_i+1 positive, its two polynomial factors have no positive zeros, and signs at large X positive. Thus G positive on the full positive axis.

Let M(X)=C prod_(i=1)^k m_i(X). At actual x,
P(x)/M(x)=(q1+1)(q2+1)
is an integer. Elementary polynomial quotient lemma: for f,g in Q[X], g!=0, if f(x)/g(x) is integer at infinitely many positive integers x->infty, then g|f in Q[X]. Divide f by g; the quotient polynomial has bounded denominator at integer x, and nonzero remainder/g tends to0, contradicting integrality for large x. Thus V=P/M is a rational polynomial. The sum q1+q2=S(x)=V(x)-G(x)-1 is a rational polynomial value, and S(x)^2-4G(x)=(q1-q2)^2.

Use the prior power-square lemma from gcd-lifting: if a fixed rational polynomial has integer square values at beta^g infinitely often, thin to parity g=2n+epsilon, z=beta^n, then its substitution beta^epsilon Z^2 is a square in Q[Z]. Constant case immediate. This is the inherited specialization of the fixed-form p-adic Subspace Theorem; reference J.-H. Evertse, May 2011, The p-adic Subspace Theorem, Theorem1.1, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf. Hence after that substitution the two high children are, in either order, values of fixed rational polynomials q_+,q_- with product G(beta^epsilon Z^2), positive for every real Z>0. Neither has a positive zero, and both positive at actual large Z, so both positive everywhere on that axis. The exact abundance identity lifts to a rational-function identity in Z because it holds at infinitely many distinct values. It asserts
P(beta^epsilon Z^2)/Q(beta^epsilon Z^2)
 = prod_(trunk i)(1+1/f_i(beta^epsilon Z^2)) (1+1/q_+(Z))(1+1/q_-(Z))>1
for all real Z>0, contradicting the limit0 at Z->0+.

This extends bounded single-root path lifting to a terminal binary fork, including the single-root 3-vertex branching topology. It does NOT handle two branches continuing after the fork, arbitrary bounded high forests, or all three-isolated-root and two-roots-plus-one-child topologies. No general bound on v2(P(5^g)) is asserted. A simple extra necessary test for r isolated high true roots in a primitive five packet with K odd>1: all roots p==1 mod2K by squarefree supply and exclusion of lower packets, so P(x)==2^r mod2K (direct2 factor absent for these packets). This is a corollary of earlier order arithmetic, not claimed new.

## 6. Audit of the K=2431 numerical example

The preceding gcd-lifting report explicitly labels K=2431=11*13*17, g=4 mod8 as a literal-filter-compatible pattern, not a genuine solution. However it is actually excluded by an elementary forced-source collision, so its 20 residual polynomial intervals are not an actual-H2 obstruction. Indeed 137 and 23 are prime; 5^68 == -1 mod137 (5^4=77,5^8=38,5^16=74,5^32=-4,5^64=16 modulo137). Whenever e==4 mod8 and 17|e, e=68 times an odd integer, so 137 divides 5^e+1. Then 137+1=2*3*23 and 23+1=8*3 supply ordinary prime3 twice. This contradicts its valuation one in E. Thus **no actual E with e==4 mod8 has 17|e**, including e=2431g in the indicated progression or odd multiples of it. This is an all-size congruence exclusion (classical Graham-style supply argument), not a new finiteness theorem or worldwide novelty claim. The preceding algebraic example remains a valid synthetic truncation test, but is vacuous as a necessity for actual solutions. The general cut/gcd theorems are not refuted. Do not claim that eliminating this particular exponent class eliminates all genuine H2.

## 7. Fixed-e and remaining quantifiers

For fixed e the intrinsic D5,X,Y are fixed. Binary high cross charge is bounded by X. Theorems A/B apply if a sequence produces fixed polynomial truncations and bounded high vertex count, but no such cut is forced for every fixed-e escaping sequence. On full binary Q=X+1 there are no positive proper leading-truncation exceptions (prior polynomial-cut theorem); that gives a scale lower bound, not a contradiction. Variable polynomial representations of general cuts incur their actual coefficient heights. Applying (1) to g=H(U) and Q(X)=2^(a-g)X+1, P(X)=5^(c+W(U))T X gives only a residual-cost/concentration restriction, weaker than existing SELF_DISPERSION/CONCENTRATION in relevant scopes, not counted new. Unbounded high vertex count, dispersed boundary factors of moving polynomial values, arbitrary incomparable supports, fixed-e escape and unbounded X all remain. No absolute bound on a,e,X or a completion-percentage increase. No official submission/assignment/lease/old repository/automation change.

## 8. Executed verification

audit.mjs exact V8 BigInt run twice with identical output: 400 synthetic positive integer forest profiles, 3 true E controls (a,e)=(2,1),(6,1),(18,4), 42 genuine nonempty upward cuts and gcd identities, 38 usable cuts for artificial polynomial regression, 1514 one-exception systems/elimination identities, 438 simultaneous systems/allocation identities, 2390 coefficient norm/zero-cluster controls, 25767 adjacent rows, 1952 exact coordinate rank and bound checks, 1000 sample odd multiples of 68 verifying modular propagation, one exact 137/23 supply collision. Arithmetic of the two proofs tested by exact polynomial maps and integer elimination; no analytic power-square theorem or terminal-fork infinite claim inferred from finite controls. Synthetic labels not asserted prime forests, and the artificial P,Q in regressions are not genuine leading truncations. No actual H2 witness. Audit commit 55e57b612d0bbe49849ad4eb2012b32bbf1c7385 blob 025441434f7a74b90c442a497f369f2955874b4e; result commit 6e5b7faf3c9c6827b024a204cd757853342ab16d blob 84835f3b8255b3d8c552761ba6050f0d2f0900dc; exact immutable readbacks. No new Lean/kernel/axiom audit or official checker run.
