# Weighted tree alphabet and primitive-order mass bounds (2026-12-05 JST)

M: mathematical proof with an exact finite contraction certificate; C: actually executed arithmetic verification; O: original H2 and #1052 not solved here. Start ledger 9fb98e9aaa2e6daed037810628d30ba6ccea1433. Exact saved H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, LEDGER_SOURCE, VERIFICATION and RESEARCH_WORKFLOW read. Targeted original proofs consulted: weighted-forest-alphabet (390d0e073bf6ae19d4dfa6351c71ed7bbe026b6f), auxiliary-prime-local-charge (b51ac23e6467218860d30ed24e61c018350188e3), and relevant prior leaf/primitive-radical, source-order, cumulative-charge and concentration records. Not a complete reproof of every archive or a literature priority claim. No official target, role, assignment or old-repository change.

## 1. Setting and improvement

Exact E: (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p for a,e>=1 and distinct ordinary primes outside {2,5}. All results apply to exact E with no additional H2 parity or congruence restrictions.

By ordinary valuation one, every ordinary prime has one incoming supplier, all ordinary descendants of a root form a complete distinct-label tree, and different actual root trees are disjoint. The tree of a prime p is intrinsic: factor p+1, omit 2 and 5, repeat with each ordinary child. If this has repeated ordinary labels, it cannot be a tree of an actual E. Let A be the set of ordinary primes whose intrinsic tree T has no repeated ordinary labels and F(T)=prod_(v in T)(1+1/v)<2. Write H(p)=sum_(v in T) h_v, W(p)=sum_(v in T) w_v, where h_v=v2(v+1)>=1, w_v=v5(v+1)>=0. Exact cancellation gives p F(T)=2^H(p) 5^W(p). Every actual ordinary prime is in A.

New: for lambda=10^-8 and EVERY sigma in (13/50,1),
   C_sigma=sum_(p in A) p^(-sigma) lambda^W(p) < infinity.
For sigma=27/100 we give the explicit C_sigma<=2^12654720396. This improves the previous fixed-charge convergence exponent 1/3. No hypothesis on depth, branching, leaf count, or the value W(p).

The significant consequence below is not just counting p: distinct primitive source indices own disjoint sets of true roots across ALL solutions by their exact multiplicative orders. Consequently the improved convergence controls the logarithmic root mass of every such packet and gives a global summability condition, without assuming common upper hosts or disjoint descendant forests between different solutions.

## 2. Exact finite-state contraction at s=13/50

Set Q=5*7*11*13*17*19=1616615. A regular unary vertex and its child are residues in the finite state set z nonzero mod5, z not in {0,-1} mod each of 7,11,13,17,19. There are 4*5*9*11*15*17=504900 states. The upward transition is z'=(2^h5^w z-1) mod Q; for regular unary vertices h+w is odd, as explained below.

Use rational x=8351/10000 >2^(-13/50), certified by x^50*2^13>1, and y=lambda as an upper bound on lambda*5^(-s). For pure transitions w=0, odd h in [1,127], build nonnegative integer matrix B with entry for every valid transition rounded up to ceil(D*x^h), D=10^10, summing entries if necessary. All omitted odd h>=129 have total weight bounded by x^129/(1-x^2); in scaled units ceiling is 3. All mixed transitions w>=1 (even ignore residue and parity conditions) have total weight <=x/(1-x)*lambda/(1-lambda); scaled ceiling is 507. Thus for ANY positive vector u, with U=max u, the full infinite transition sum in row i is at most
   (B u)_i/D + (3+507)U/D.

The executed integer certificate establishes
   100[(B u)_i+3U] <=99D u_i
   200[(B u)_i+510U] <=199D u_i
in EVERY one of the 504900 rows. There are 14207760 finite pure transitions. Vector entries min=1001, max=1623223. Independent direct C++ verification uses 128-bit integer accumulators and exact multiprecision rational weight rounding, and gives minimum full slack 1989855841210400 in the second scaled inequality. Therefore the true infinite transition operator satisfies A_reg u <= rho u with rho=199/200. This is a certificate, not inference from numerical eigenvalues; exploratory floating-point spectral-radius calculations were used only to select the modulus/exponent. Tail and mixed contributions are explicitly bounded.

By induction the total weight of all regular paths of any finite length from a given state (including the empty path) is at most K=200 U/min(u): A_reg^j 1 <=rho^j U/min(u) componentwise. For the first unary vertex of a run above a marked vertex, ignore its lower state and all restrictions. Total weight of its multiplier choices is <=f=x/[(1-x)(1-lambda)]. Hence each run of unmarked unary vertices has total weight <=G=1+fK, uniformly over the fixed child label or residue.

## 3. From paths to arbitrary complete trees

Re-use and spell out the prior weighted-forest skeleton argument. By distinct ordinary labels and incoming valuation one inside a complete tree, for each q=7,11,13,17,19 there is at most one vertex equal to q and at most one vertex congruent -1 mod q (such a vertex supplies q). Mark these at most ten vertices. Also mark 3 if present, the at-most-one vertex congruent 2 mod3 (would supply 3), and its parent if present. This gives at most three more exceptional marks. Outside these marks all vertices are 1 mod3; an unmarked unary vertex whose child is not the marked 2 mod3 vertex or 3 has h+w odd from p+1=2^h5^w child modulo3. The parent of 3 is itself the marked 2 mod3 vertex. Thus any two consecutive unmarked unary vertices satisfy the required transition. Mark every true leaf and every vertex with at least two ordinary children. A tree with L leaves has <=L-1 branching vertices, so number N of marks is <=2L+12 (we use 2L+14 for convenience). Every unmarked vertex is unary. Contract unmarked runs to obtain an ordered rooted skeleton of N marks, with N slots for runs (N-1 edges plus possible run above top mark). There are at most 4^N ordered rooted skeletons; a canonical order by actual child labels suffices to count every intrinsic prime tree. Given shape and all h,w choices, labels are uniquely determined by the row recurrence. Dropping invalid primality, distinctness, and extra residue restrictions only enlarges the sum. For each marked vertex total multiplier weight <=f; each slot has total <=G by section 2. Thus the contribution at fixed L with the exponent s is bounded by (2L+14) D0^(2L+14), where D0=4 max(1,f)G.

Take delta=sigma-s>0. Since actual leaves are ell=2^h5^w-1 with h>=1,w>=0 and distinct pairs (h,w), the jth smallest cost h+w is >=sqrt(j) (there are at most t^2 pairs of cost <=t). Therefore sum_leaf(h+w)>=(2/3)L^(3/2). The extra exponent delta contributes at most 2^[-(2delta/3)L^(3/2)] regardless of the number of other vertices. From p F(T)=2^H5^W and F(T)<2, p^-sigma lambda^W <=2 prod_v(2^h5^w)^(-sigma) lambda^w. Summing gives the finite upper bound
   C_sigma <=2 sum_(L>=1) (2L+14) D0^(2L+14) 2^[-(2delta/3)L^(3/2)].
Thus all sigma in (13/50,1) work using the same fixed contraction, with constants depending on sigma. For sigma=27/100, exact f,K,G give D0<=2^25. Put d=25, L0=ceil((6(d+1)/delta)^2)=243360000. Bound 2L+14<=2^(2L+14); for L>=L0 the exponent is <=(d+1)(14-2L); geometric tail plus the L<L0 terms give C_sigma<=2^[(d+1)(2L0+14)+bitlength(L0)+4]=2^12654720396. No infinite computations or unproved analytic hypothesis in this theorem.

## 4. Mass-charge inequality and the binary full source

All logs in this section are base 2. Take any finite collection of actual distinct complete ordinary root trees, disjoint within the collection. Let R be their root set, r=|R|>=1, P0=max R, L=sum_(p in R) log_2 p, and W=sum W(p). The weighted sum over R is >=r P0^-sigma lambda^(W/r) by Jensen's inequality (convexity of exp). If one uses any larger total cross-charge bound W0>=W the same lower bound holds with W0. Since r>=L/log_2 P0 and t lambda^(W/t) increases for t>0, the exact useful consequence is
   (L/log_2 P0) P0^[-sigma-log_2(1/lambda)*W/L] <= C_sigma.     (1)
For arbitrary delta>0, split L at log_2(1/lambda) W/delta, obtaining
   L <= max{ log_2(1/lambda)*W/delta, C_sigma P0^(sigma+delta) log_2 P0}. (2)
This does not assume a bound on cross-charge or on root count. For the induced prefix of any actual binary forest consisting of labels <=P0 (downward closed since children strictly smaller), its frontier consists of disjoint complete root trees, and exact cancellation gives H+log_2(5) W=L+log_2 F< L+1. Thus (2) controls the sum H of the dyadic valuations of ALL vertices in the prefix, not just the roots. Empty prefix has H=0.

For the whole binary source, let X=v5(2^a+1)+sum_(D2) w. Recall v5(2^a+1)<=2 in E: if nonzero, a=2s with s odd and LTE gives 1+v5(s); if >=3 then 50 odd-quotient divides a, so 41 and 101 both occur from 2^50+1 and both supply 3, contradiction. Hence full ordinary root product has L> a-5, W<=X. In ANY sequence a->infinity with X=o(a), (2) gives P0>a^theta eventually for EVERY fixed theta<50/13: take sigma>13/50 and delta>0 with theta(sigma+delta)<1. Otherwise L=o(a) is contradicted. More strongly, for any such theta, the total dyadic charge on binary vertices of labels <=a^theta is o(a), by (2) for the prefix. The full binary charge is a-Y with Y=floor(X log_2 5)=o(a); hence asymptotically all of it lies above that threshold.

If X<=K is fixed, summability gives # {p<=P: W(p)<=K}=o_K(P^sigma), because their unweighted p^-sigma series is bounded by lambda^-K C_sigma and its tail tends to zero. This yields L=o_K(P^sigma log_2 P), uniform over all such root subsets, and hence
   P0/(a/log_2 a)^(1/sigma) -> infinity
along any divergent bounded-X family. At sigma=27/100 the exponent is 100/27=3.703703...; for every theta<50/13 there is also the all-large-a polynomial lower bound above. In particular fixed K and additional hypothesis P0<=a^theta with theta<50/13 imply FINITELY many a (not universally imposed). For rational theta<100/27 an explicit sufficient dyadic cutoff j is any integer j>=4 with 2^[(1-27theta/100)j]>2 C_sigma lambda^-K theta(j+1) and 2^(1-27theta/100)(j+1)>j+2; monotonicity excludes all later intervals [2^j,2^(j+1)). This is an effective conditional a-bound, no claim of absolute finiteness. Constants huge.

## 5. Distinct primitive orders across DIFFERENT solutions

Write a=b*u, b dyadic, u odd. For each d|u put n=b*d, D=b phi(d), Q_n=Phi_(2d)(2^b). The ordinary true roots of the packet are exactly ordinary primes dividing Q_n, with multiplicity one. Every such p has ord_p(2)=2n: ord_p(2)=2b*d0 for d0|d, and if d0 proper then p already divides the distinct factor Q_(b*d0) in the same source, violating ordinary valuation one. This shows different n have disjoint ordinary TRUE-ROOT sets even in different solutions. Descendants may coincide across different solutions; we do NOT claim otherwise. The packet's roots, complete forest and its total cross-charge W_n are intrinsic and depend only on n, whenever the packet occurs in E. In particular no common host required.

Let P_n=max ordinary roots (ignore packets with none), L_n=sum log_2 p over its roots. The Mobius normalized factor Q_n/2^D=prod_(v|rad(d))(1+2^(-m v))^mu(rad(d)/v), m=b*d/rad(d), is >=1/3: total 2^(-m v) over odd v<=2/3 and each factor/inverse is >=1-2^(-m v). With v5 source<=2, this gives L_n>=D-log_2 75>D-7. Also D>=n/sqrt(2 omega(d)+1)>=n/sqrt(1+2 log_3 n): for increasing odd prime factors q_i>=2i+1, (q_i/(q_i-1))^2<=(2i+1)/(2i-1), product telescopes. For all large n ordinary roots therefore exist and L_n>=D/2.

Now sum (1) over ALL distinct n occurring as primitive packets in some actual E:
   sum_n (L_n/log_2 P_n) P_n^[-sigma-log_2(1/lambda)*W_n/L_n] <= C_sigma.   (3)
The direct five charge, if present, only increases W_n and makes the lower bound smaller, so (3) holds. The exact order argument prevents double-counting roots, despite descendant overlap.

In the bounded LOCAL-charge family W_n<=K, (3) implies in particular
   sum_n (D-7)_+/(P_n^sigma log_2 P_n) <= C_sigma lambda^-K.
Also the fixed-charge o-count estimate yields P_n/(D/log_2 D)^(1/sigma) ->infinity along every divergent sequence of such indices. This applies even if the host's other packet charges are unbounded. Thus for every fixed theta<50/13 only finitely many such n can satisfy P_n<=n^theta, without bounding omega(d) or requiring n to be prime. The same conclusion holds with W_n=o(D) along a sequence, by (2) and the elementary lower D>=n/sqrt(1+2 log_3 n).

Quantitative global counting: for fixed K and B>0 let N_K,B(A) count distinct actual primitive indices n in [A,2A] with W_n<=K and P_n<=n^B. Each term of the bounded-charge series is >=c_B A^(1-sigma B)/(log A)^(3/2) for A sufficiently large. Since the tail of this convergent series tends to zero,
   N_K,B(A)=o_(K,B)(A^(sigma B-1) (log A)^(3/2)).
At sigma=0.27 and B=6 this is o_K(A^0.62 (log A)^1.5). This is a new conditional sparsity bound on actual source indices across solutions; it is NOT a bound on the number of unrestricted E solutions. It does not assume any supply uniqueness across distinct solutions beyond the exact order of their TRUE roots.

## 6. Companion five-source estimate at arbitrary polynomial scales

For clarity a second, elementary weighted alphabet works with the opposite dyadic charge. For every positive integer m let t=1/m and lambda_m=1/(32m). For any complete intrinsic prime tree, p^-t lambda_m^H(p)<=2 prod_v(2^-t lambda_m)^h_v 5^(-t w_v). Ignore all primality and residue restrictions and count ordered rooted trees with k vertices by <=4^(k-1). The sum of weights at one vertex is
   f_m = (2^-t lambda_m)/(1-2^-t lambda_m) *1/(1-5^-t)
       <=2/31.
Indeed (1-1/(2m))^m>=1/2 by Bernoulli, so 1-5^-t>=1/(2m). Consequently
   sum_(p in A) p^-t lambda_m^H(p) <= 2 f_m/(1-4 f_m)<=4/23<1.
This bound does not use the new large matrix. Apply the same Jensen argument to an actual five-source prefix, now weighting by its total dyadic charge H<=Y=floor(X log_2 5) and use t=1/m as small as necessary. If e->infinity with X=o(e), for EVERY fixed B>0 the total own-base five-charge on vertices <=e^B is o(e) (choose m>2B and delta=1/m). Full five-source self charge is e-X. Its ordinary root product has log_2 mass >e log_2 5-1, so largest five root exceeds e^B eventually for EVERY fixed B. This improves the trivial root-count argument in the range X=o(e) but not necessarily o(e/log e). Neither source can be assumed to have its roots bounded by such a polynomial.

## 7. Reproduction and limitations

Run python certify.py (do NOT use -O), requiring numpy/scipy; local versions numpy2.3.5/scipy1.17.0. It deterministically regenerates the 504900-entry vector.i64, SHA256 998aa17c71dc40c78b8681287bcfd57f80b6fce0dc852a7d450e87431a854a0a. Use g++ -O3 -std=c++17 independent.cpp -o independent (do NOT define NDEBUG) and ./independent in same directory for separate exact row verification. The generator uses only sparse integer operations with overflow checks; the verifier independently enumerates every residue and transition and computes rounded weights with arbitrary-size integers and row sums with 128-bit integers. Both generator and verifier actually executed twice, outputs byte-identical, 504900 rows and 14207760 transitions each time. [verification.json](verification.json), [independent.json](independent.json). Local Git blobs of all four published scripts/outputs matched exact readbacks. The generated 4,039,200-byte vector is not committed, as the exact generator reproduces it. Exploratory floating-point runs were not counted as proof. The two computations verify the finite inequalities; the forest/summability proof is on paper and not proof by testing actual solutions.

No local Lean/Lake, command checks returned absent; no new Lean acceptance or active verification imports. No official checker/submission/role/lease/beat/note. Original H2 still OPEN in the shared ledger. Direct public #1052 page retrieval unavailable in this turn. Neither a universal upper bound on largest roots nor an upper bound on a,e,X follows here. In bounded-X divergent families the necessary binary maximal-root scale is now >a^(50/13-epsilon) and nearly all dyadic charge must be at huge labels. In unbounded-X low-relative-transfer families analogous local mass escapes apply; large-transfer regimes with a,e comparable to X still possible in the analysis. This narrows the precise shape of an escaping family but does not exclude it, and no completion percentage increase is claimed.
