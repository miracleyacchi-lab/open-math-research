# Erdős 1052 — bounded two-vertex frontiers and rational proper-product obstruction for nested exact sources

2026-12-05 JST. M: mathematical derivation; C: executed exact finite checks; P: arithmetic Lean candidates; O: original H2 remains OPEN.

## 1. Setting and provenance

Use exact FiveSupport E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P is a finite set of distinct ordinary primes outside {2,5}. Ordinary valuation one gives complete downward forests D2,D5 with unique ordinary supply and disjoint labels. Each row is p+1=2^h 5^w prod_child q, h>=1,w>=0. Write F(S)=prod_(p in S)(1+1/p), X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Exact identities are (1+2^-a)F(D2)=T=5^X/2^Y, (1+5^-e)F(D5)=2/T, Y=floor(log2 5^X), F(P)<2.

Starting ledger b0b19951f232b77c9788fd127615779566286f6f (2424 lines), source pointer 2af18641bc79b67323f67bc34727402349b5560e, verification bcec3ec0a1c0ed584594f683baf2ca583a594cfb and exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved. Original target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 unchanged. Read stable-source-cores proof be7e7f6585e43989c027c27a02ad9328917d2ec1, two-path-witness fc319982266a23fc49a34201018c1bc1c04f5985, leaf-packet-attribution 53a537a06ec0ec921fb040b76d4e6bf9c69db0f3, low-transfer-cone, weighted-forest-alphabet, support-antichain, transfer-spacing, unrestricted one-ray irrationality a1a10db15bbd25d4c8230ed0fe81f08b15b26b96, multiray barrier and compactness originals, and targeted close-inclusion/charged-core/correlated-ray entries. This is a continuity review, not a line-by-line reproof of the archive or a literature-priority assertion. Public problem https://www.erdosproblems.com/1052 and Formal Conjectures current 1052.lean mark it open. Inherit the effective single-path gap from two-path-witness, the elementary path tail, and the stable-core extraction. New: force two actual bounded minimal high vertices and their disjoint complete descendant trees; exact rational tail majorant and prime corrections; stronger repeated frontier-pair attribution in both-source residual unions; positive rational proper-product separation for any number of growing rays of a nested exact source; scaled extension-digit obstruction. Only the optional transcendence refinement uses Ridout's theorem (1957, DOI 10.1112/S0025579300001182); the other results are elementary.

## 2. An exact uniform high-vertex tail

For every ordinary leaf ell, ell+1=2^h5^w. Leaves are distinct. In a path partition formed by selecting one child per internal vertex, every path starts at a leaf. Upward labels satisfy p_next-1>=2(p-1). Hence on that path the sum of reciprocal labels greater than an integer cutoff M>=2 is bounded by
min(2/M,2/(ell-1)) <= min(2/M,4/(ell+1)).
Indeed the first label >M has p-1>=M, and from the bottom of the whole path the same geometric estimate starts at ell-1. The rightmost inequality holds for ell>=3. Thus independently of total transfer, depth, branching, or number of leaves,
sum_(p in S,p>M) 1/p <= U(M):=sum_(h>=1,w>=0) min(2/M,4/(2^h5^w)).
This improves the use of a rectangular counting envelope by an exact computable rational bound. For t=5^w<=2M let H_w=floor(log2(2M/t)), including H_w=0. Put W0=least nonnegative w with 5^w>2M. Summing the finite constant part and the geometric parts gives
**U(M)=sum_(0<=w<W0)[2H_w/M+4/(2^H_w 5^w)]+5^(1-W0).**       (1)
No numerical logarithms are needed: H_w=bitlength(floor(2M/5^w))-1. For w>=W0 all h>=1 are in the geometric regime. U(M)->0 by convergence of the smooth-grid series (or the earlier O((log M)^2/M) envelope).

For finite inspection limit C0, one can subtract the term for each smooth pair 2^h5^w<=C0 whose label ell is not an ordinary prime. At inspected actual prime pairs replace the old term by min(2/M,2/(ell-1)). All uninspected pairs retain the old bound. This gives a rigorous rational U'(M,C0)<=U(M). Primality tests for inspected labels must be exact, or retain uncertain labels without subtraction. No assumption that all actual leaves are in the inspection range.

From 1-exp(-x)<=x,
**0<=F(S)-F(S intersect[1,M]) <= F(S) sum_(p>M)1/p < 2 U(M)**   (2)
when F(S)<2 and the tail is nonempty; non-strict <=2U suffices. U' can replace U.

Two optional charge-sensitive simpler bounds for M=2^b: if total ordinary five charge of S<=K, at most K mixed leaves and at most pi(b) pure leaves <=M, since pure Mersenne prime exponents are distinct primes. All higher pure leaves contribute <=4 sum_(h>b)2^-h=4/M. Thus U2,K=2(pi(b)+K+2)/M is another valid tail bound. If total dyadic charge<=K, every leaf costs h>=1, so U5,K=2K/M. These require the stated actual charge bounds; (1) does not.

## 3. Two bounded minimal high vertices, not merely two paths

For any integer B>=0 define the frontier of a finite complete ordinary forest S by
A_B(S)={p in S:p>B and every ordinary child of p is <=B}.
An empty child set satisfies the condition. Elements are pairwise incomparable: if p ancestor of q>B, its first child along that route is also >B. Distinct frontier vertices therefore have disjoint complete descendant trees.

In the downward-closed prefix S_M={p in S:p<=M}, M>=B, every vertex >B descends (possibly zero steps) to a vertex of A_B(S) intersect(B,M]. If that set has cardinality zero, S_M=S_B. If it has cardinality one, say p0, every >B vertex in S_M is an ancestor of p0. Unique parentage implies that all these vertices form ONE ascending path, including all intermediate vertices because each intermediate label is <=M and >B. The path edge multiplier includes siblings, so it is an integer >=2. This argument allows arbitrary unbounded forest shape above M.

Inherit from two-path-witness Section3: for a rational R>1 that is not F(A) of ANY finite ordinary-prime subset, for each B there is a computable positive rational delta_B(R) such that a subset of primes <=B plus at most one ascending path of distinct vertices >B has product separated from R by at least delta. That proof permits arbitrary integer edge multipliers, and either a new path or a continuation from the prefix. No new use of unproved multiray irrationality. The targets with reduced denominator supported on {2,5}, and R_e=2/(1+5^-e), meet its no-finite-equality assumption (largest prime in the denominator in the former case; v2(R_e)=0 in the latter).

Choose M>=max(B,2) such that 2U(M)<=2 delta_B(R)/3, possible effectively by (1). Alternatively any exact upper tail bound with delta/4+2U'<delta works. If S has F(S)<2 and
|F(S)-R|<=delta_B(R)/4,
then (2) implies |F(S_M)-R|<=11delta/12<delta. If there were at most one minimal high vertex in S_M, its product would satisfy the one-path separation, contradiction. Thus
**#(A_B(S) intersect(B,M])>=2.**                             (3)
The witnesses are actual bounded prime labels, each with its intrinsic entire factorization/descendant tree. Their ancestors need not be distinct true source roots, and their paths may meet later. The new point is a computable upper cutoff on two incomparable first-crossing vertices, independent of total leaf count/transfer; it is not just a finite bound on bottom leaves.

For exact E use F(P)=2/[(1+2^-a)(1+5^-e)]. For a fixed B first choose E0 such that 2*5^-E0<=delta_B(2)/8; for e>=E0 and sufficiently large a use R=2. For e<E0 use the finite targets R_e above, with error R_e-F(P)<2*2^-a. Take common M and a threshold A0 from the minimum of the finite gaps. Every exact E with a>=A0 then satisfies (3). No bound on X or e. If a is bounded, the inherited e<=a*2^a bound (with small a treated separately) bounds e as well, hence the support is determined by finitely many source pairs. This is not a uniform absolute a cap.

### Numerical example, no high-label cutoff assumption

Use the inherited executed delta_7(2)=2/49, from previous verification.json (blob 9cfc445da17d4f3eff9680802d3ed24e3d7dd85e). Formula (1) with 20 previously certified target/cutoff pairs yields finite M values in the new verification.json. For R=2,B=7, unfiltered U gives M=16384 with the chosen two-thirds-tail margin. Inspect actual smooth pairs 2^h5^w<=131072=64*2048 by exact trial division, retaining 22 ordinary prime labels. At M=2048 the corrected tail bound is exactly
U'=163539354899020552496576983160810237359/13005461162197862419611189196537344000000.
Direct integer cross multiplication verifies
2 U'+2*(2^-8+5^-41)<2/49.
Therefore in EVERY E with a>=8,e>=41, there are at least two incomparable p in (7,2048] whose ordinary children all lie in {3,7}. Enumerating that FINITE candidate set gives 32 possible ordinary primes (p+1's non-2,5 part one of1,3,7,21), and 303 unordered pairs with disjoint child sets. This enumeration is only a description of the necessary frontier pairs, not a proof that any pair extends to H2. No assumption of upper bound2048 on entire support. Exact known control (a,e)=(18,4) outside H2 has frontier labels 11,13,19,79 at this B,M.

## 4. Shared exact subtrees across different sources/solutions

Apply (3) to the finite rational-target reduction for bounded-charge marked base and prime-power packets in two-path-witness Section6: for any fixed charge bound K and B, all sufficiently high-index marked packets are close to one of a finite computable set of rational targets with denominator supported on the own base. The earlier proof chooses large m first using the finite normalized ratios gamma^W/beta^z>1; bounded m then uses gamma^W/beta^z*(1+beta^-m)>1. We inherit that reduction rather than count it anew. Take the minimum gaps and common M. This forces two bounded actual frontier labels >B in each sufficiently high marked packet, with disjoint complete descendant trees. Therefore bounded-X divergent a forces infinitely many distinct marked packet labels sharing a fixed incomparable pair of actual primes >B, for every fixed B (the pair depends on B). This strengthens the earlier repeated-leaf-pair necessity.

More generally use stable-source-cores Section3: at bounded X, after extracting fixed X,e and finite stable binary source core C2, residual true-root sets can be chosen pairwise disjoint. Removing complete core components leaves genuine residual forests S_j, with
F(S_j)->R=T/F(C2)>1.
Indeed F(C2)<=F(D2,j)<T. Complete cancellation writes F(C2)=2^Hc 5^Wc/Qc, where Qc is its actual ordinary root product. Thus R is rational with reduced denominator supported on {2,5}, even if it contains large ordinary primes in its numerator. Apply (3) to this residual target for ANY B, without needing B>=max C2. By finite pigeonhole an infinite subsequence contains the same two incomparable primes >B with all children<=B, hence the same disjoint complete descendant trees. Their labels cannot be residual true roots in more than one member each by root-set disjointness. Discard those at most two members: both are INTERNAL vertices (nonroots with ordinary parents) in every remaining member. No claim their parents coincide across solutions.

For X->infinity, a,e->infinity. In the finite-stable-core alternative of stable-source-cores Section4, remove BOTH fixed whole cores C2,C5, C=C2 union C5. Residual union is a complete forest with F(S_j)->R=2/F(C)>1; F(C)<2 and denominator of R again supported on {2,5}. Residual true-root unions of both colors can be chosen globally pairwise disjoint. The same two-subtree conclusion holds on the union, even if individual source limiting ratios are irrational. A fixed pair can also be source-colored after thinning. If there is an infinite stable core instead, the earlier escaping charged-layer alternative remains open. We do not assume all stable cores finite in general.

Thus for any prescribed B, a family with no infinitely repeated incomparable frontier pair above B cannot have such divergent residual sequences. In particular if every two residual forests have at most one common B-minimal vertex then only finitely many sufficiently large members can occur: the number is bounded by the finite number of candidate unordered pairs from (B,M]. This implication is not a proof of the shared-pair hypothesis. Iteratively thin at increasing cutoffs beyond all previous M, and take a diagonal subsequence. For each fixed t, all sufficiently late members share t pairs in disjoint height windows (2t distinct labels), each pair separately consisting of incomparable complete subtrees. Pairs from different windows need not be mutually incomparable. This construction proves repeated large intrinsic subtrees despite pairwise disjoint true-root unions, not a common-upper-host assertion or a uniform absolute upper bound.

## 5. A rational obstruction for positive proper products of normalized rays

This section addresses a different real residual regime: a hypothetical strictly nested sequence of actual binary forests at FIXED X with bounded number of leaves, and a_j->infinity. We do NOT assert an arbitrary H2 family contains such a nested sequence. In particular prior odd-e strict inclusion already excludes that parity, so the result is an obstruction for surviving other-parity inclusion regimes or other actual nested sources.

### 5.1 Reduction to finitely many pure growing rays with exact endpoints

Leaf status and child sets are intrinsic; under complete support inclusion all leaves and branching vertices persist. Bounded leaf count bounds number of branch vertices (<=leaf count); monotonicity makes all leaves and all branches stationary after some stage. The sum of binary w is nondecreasing, while c_j=v5(2^a_j+1)=X-sum w is nonnegative and nonincreasing. It is eventually constant; thereafter all new vertices are pure (w=0). After a fixed stage all new vertices are unary and extend existing root paths, since new leaves/branch points no longer occur. Unique supply forbids any old internal child being reused by a new vertex. Thus finitely many independent ascending paths remain, with fixed other roots; drop the finitely many stationary paths by waiting until their final endpoints. Denote number of growing paths by r and their anchor labels by b_i. Each grows unboundedly. Let h along each new path be the pure multiplier exponent, so every edge p_new=2^h p_old-1, h>=1.

Take a fixed anchor stage with exponent a_*. For the j-th subsequent actual source let H_(i,j) be the total dyadic multiplier exponent from b_i to its current actual endpoint p_(i,j), and set
S_j=sum_i H_(i,j), x_(i,j)=p_(i,j)/2^H_(i,j).
Then every H_(i,j)->infinity, x_(i,j) decreases (possibly unchanged between a pair of stages) to positive alpha_i in [b_i-1,b_i]; indeed each new row subtracts 2^(-H_new) from the normalized value. Each finite x_(i,j)>alpha_i because every ray grows infinitely. All fixed roots and direct5 charge give a fixed positive odd integer C with
C prod_i p_(i,j)=2^a_j+1,
a_j=a_*+S_j by exact dyadic balance (Y is fixed).
Thus, putting L=2^a_*/C,
**prod_i x_(i,j)=L(1+2^(-a_j)), prod_i alpha_i=L.**           (4)
If r=1 this would give rational alpha_1, contrary to the prior prime-ray irrationality theorem. Hence r>=2 in this regime. All arguments below for r>=2 use (4) as essential exact source data, not just rational product of independent ray limits.

### 5.2 Positive proper-product theorem, arbitrary r

Let f(z)=sum_(J proper subset of {1,...,r}) c_J prod_(i in J) z_i, a multiaffine polynomial with nonnegative rational coefficients, at least one positive coefficient for a nonempty J. A constant term is permitted; the product containing ALL r variables is excluded. Claim
**f(alpha_1,...,alpha_r) is irrational.**                    (5)
This is strictly more than individual ray irrationality or rationality of the full product.

Proof: define u_i=x_(i,j)/alpha_i>=1, each >1, so prod_i u_i=1+2^-a_j. Every subset product ratio is <=that full ratio. Positivity gives
0<f(x_j)-f(alpha)<=f(alpha) 2^-a_j.                          (6)
Suppose f(alpha) is rational and choose a fixed positive integer D clearing its denominator and all coefficient denominators. Put m_j=min_i H_(i,j), which tends to infinity. Each proper product of x has denominator dividing 2^(S_j-m_j); hence D*2^(S_j-m_j)*(f(x_j)-f(alpha)) is a positive integer. By (6),
1<=D f(alpha) 2^(-a_*-m_j),
impossible as m_j->infinity. QED.

In particular for any nonnegative rational c_i not all zero,
**sum_i c_i/alpha_i is irrational**, since multiplying by L gives a positive combination of products missing one coordinate (r>=2). Every nonempty proper subset product is irrational as well.

A finite-pair version: let j<j' be actual nested stages with f(x_j)>f(x_j'). If D_c clears only coefficient denominators and v is the reduced denominator of the rational value f(x_j'), then every coordinate ratio x_(i,j)/x_(i,j')>=1 and the full ratio is (1+2^-a_j)/(1+2^-a_j')<1+2^-a_j. The same denominator argument gives
**2^(a_*+m_j)<=D_c v f(x_j').**                              (7)
Thus a fixed finite target denominator cannot persist when a genuine positive proper-product decrease occurs at high m_j. This is a computable arithmetic necessary condition on actual pairs in the stated fixed-ray framework, not a uniform bound on all pair differences.

### 5.3 Optional transcendence refinement

Use Ridout (1957), Rational approximations to algebraic numbers, Mathematika 4,125–131, DOI 10.1112/S0025579300001182. The standard dyadic-denominator corollary (also stated in M. Waldschmidt's lecture notes https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/AWSLecture2.pdf, Theorem 2.37, and Y. Bugeaud https://www.numdam.org/item/10.5802/jtnb.749.pdf, section 2) says an irrational algebraic real number cannot have infinitely many rational approximants with reduced denominator a power of 2 and error <q^(-1-epsilon) for fixed epsilon>0.

There is a fixed i with H_(i,j)<=S_j/r along infinitely many j. Since x_(i,j)-alpha_i<=alpha_i 2^-a_j and its reduced denominator is exactly 2^H_(i,j) (p odd), for r>=2 these give error <q^(-3/2) eventually on that subsequence. Alpha_i is irrational by (5), hence transcendental. Because the full product L is rational and nonzero, at least two of the alpha_i are transcendental (exactly one is incompatible with the algebraic field being closed under division). In r=2 both are transcendental. If m_j>=epsilon S_j on infinitely many j, (6) similarly gives transcendence of EVERY f in (5), using denominators dividing a fixed coefficient denominator times 2^(S_j-m_j); the S-denominator version of Ridout with a fixed finite set of primes applies. No such balance of heights is established uniformly. The elementary irrationality and next theorem do not require any external analytic result.

## 6. New obstruction to isolated or sparse extension blocks at the actual source scale

For consecutive actual stages define nonnegative scaled increments
s_(i,j)=2^a_j (x_(i,j)-x_(i,j+1)).
Each is a finite binary sum of the form sum_(new vertex on ray i) 2^(-d), d=H_new-a_j integer, all d distinct within its ray. They are bounded by alpha_i, since x_i,j-alpha_i<=alpha_i 2^-a_j. Thus all d>=-D0 for a fixed integer D0 with 2^D0>=max b_i. There is at least one new vertex each step. For any ray with a new vertex the increase of its H is >=a_j-D0-H_(i,j)>=a_*+(r-1)m_j-D0. Therefore a_(j+1)-a_j->infinity without an assumed jump ratio.

Multiply the exact difference of the products in (4) by 2^a_j and telescope by changing one coordinate at a time:
L(1-2^(-(a_(j+1)-a_j))) =
sum_i s_(i,j) prod_(k<i) x_(k,j+1) prod_(k>i) x_(k,j).
Any subsequential cluster point s_i of the bounded vector exists by compactness, and satisfies
**sum_i s_i prod_(k!=i) alpha_k=L**, with s_i>=0 not all zero. (8)
If all s_i were rational, this would contradict (5). Hence EVERY cluster point of the scaled extension vector has at least one irrational coordinate. In the two-growing-ray case at least one coordinate is transcendental: if s1,s2 were both algebraic, substituting alpha2=L/alpha1 in (8) gives the nonzero polynomial s2 alpha1^2-L alpha1+s1 L=0 with algebraic coefficients, contrary to Section5.3.

A useful elementary consequence: for EVERY fixed integer K>=0 there exist integers B_K,J_K such that for every j>=J_K,
**more than K new vertices across the growing paths have H_new in [a_j-D0, a_j+B_K].**  (9)
Here H_new is the cumulative exponent from that ray's fixed anchor, not the single local h. To prove this, assume the negation. Choose j_m increasing with at most K new vertices whose shifted digits d are <=m. Along each ray digit positions are distinct and >=-D0. Diagonalize the finite 0/1 occurrence at every shifted integer position; the limiting vector has at most K total nonzero digits (any K+1 fixed positions would violate the finite condition for sufficiently large m). Its coordinates are finite dyadic sums, hence rational. Tail past position T is uniformly <=2^-T per ray, so the limiting occurrence vector indeed gives a cluster point of the actual s_(i,j). This contradicts (8). Thus (9).

In particular an infinite fixed-X nested family with bounded leaves cannot have a uniformly bounded number of new vertices per extension, and cannot have uniformly sparse new multiplier words in ALL fixed shifted windows after their large jumps. This is a new local-at-source-scale density condition, rather than a bound on total path length or on an arbitrary externally chosen multiplier alphabet. The constants B_K,J_K are existential from the compactness proof, NOT an effective numerical cutoff or a universal bound on a. There may be families with growing B_K and arbitrarily complicated local blocks; these are not excluded. No assumption of synchronized first or second heights is used. The theorem says nothing about arbitrary incomparable supports unless the nested framework is separately proved.

## 7. Verification and limitations

Executed audit.mjs twice, byte-identical outputs. Source commit 31a39babf905b757d733f8bbba14d40ce1070003, exact readback blob 00364dcc60f1613ee24e61b8145e2bf03e9384e4; verification.json commit f34cd2f18e1d1140c0aba5a828b28258a4d2ac9d, blob f17eca4a66fb02b1421c5bcc24f26b116b9cfda6. Counts: 4713 evaluations of the exact infinite-tail formula, 120 independent finite rectangle plus geometric exterior comparisons, 68 inspected smooth-pair corrections, 6029 distinct exact trial-division tests, 20 target/cutoff table rows, 275 genuine local distinct-label prime trees with F<2, 700 sampled unions, 4203 frontier and product-tail checks (3483 unique-frontier-chain controls), 846 incomparable/disjoint-descendant pairs. Three known exact E controls outside H2, one close to R2 at B7. 551 finite rational normalized endpoint models, 551 positive proper-product/denominator/finite-pair controls each; 1600 multiray telescopes on relaxed finite odd-integer multiplier words, 6410 shifted-digit checks. exactGapSteps=0 retained: NO actual infinite or consecutive nested H2 witness was tested or discovered. Some endpoint models group composite integer factors; they are only finite arithmetic controls of the inequalities. The original prime source root equality in the infinite argument is mathematical input, not inferred from these tests.

Independent Python Fraction / integer trial-division control actually executed locally: rectangular tail plus exact exterior, all even smooth numbers through131072 identified by stripping 2,5; confirmed exact U' fraction, 22 prime pairs,32 candidates,303 disjoint pairs and strict cross-multiplied threshold. This small independent check does not reproduce all random JS profiles. Full audit reproduces with node audit.mjs > actual.json from this directory and cmp verification.json actual.json, using previous two-path-witness/verification.json as fixed input (blob above). No finite computation is a proof of general H2.

Arithmetic candidates ResearchVerification/Erdos1052/SharedFrontierRayGapArithmetic.lean, source commit ad0add6934520fb92a4da28e483b948786553aa3, readback blob 6f9d32e1b9f84e26c98eef4fde4c45860fb40c27; active import 3fb56e5486dc76dba476cddf0f55c05566cff6e3, immutable root blob 54f4158658d2011450c04940b9393410a7e4869e. Three arithmetic helpers only (frontier error budget, finite denominator inequality, two-coordinate telescope), not formalization of entire forest, compactness or transcendence argument. Local command-v lean/lake absent. Previous exact TwoPathWitnessArithmetic run47481067875 job145551881246 at 4f57a0220a23c9dfc4fc2914f260724d34eaf2be independently queried completed success incl pinned coverage/build/kernel/axiom and verified commit; prior evidence only. Current exact CI status recorded separately.

O. Original H2/#1052 OPEN. Bounded-X nonnested repeated large-subtree attribution and unbounded-X infinite-stable-core alternatives remain. Even in nested bounded-leaf branch, (9) does not exclude unboundedly complicated extension windows. No absolute bound on a,e,X, leaf count, or number of possible shared pairs established; no progress percentage increase. No official submission/checker, assignment, lease, beat/note change or old-repository writes.
