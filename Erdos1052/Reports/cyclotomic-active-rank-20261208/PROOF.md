# Cyclotomic active-factor rank: effective local order and residual bounds (2026-12-08 JST)

Status M/C/O: paper proof plus exact integer regressions; literal H2 remains OPEN. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, saved declaration b9ea54b770ec502f2dc5884bfa3e4178546b9985 reread unchanged (both e parities and every literal filter). Start main d5634e887ab931d8977cf650390cc5432701acd8, ledger cc1d9f16dc44d4c786df2522350e20d76a5530b9 (1407233 characters). Retrieved entire ledger, reviewed recent and targeted earlier source-order, cyclotomic packet, charge concentration and polynomial results. Read previous direct-source-cluster-rank d8664d64a444b04c64fedb29cc433eea4cdf6269, unit-signature 60d9e018085f382bfc786acbb4c5e9150e0e8834, literature audit 140db5f45620d39012c9a2317920b06208f47f2c, exact target, workflow/source pointer/verification. Not archive-wide independent reproof or worldwide priority claim. Public problem index https://www.erdosproblems.com/1052 retrieved with OPEN status; publisher records Subbarao-Warren (1966), DOI10.4153/CMB-1966-018-4, and Graham (1989), DOI10.1080/00150517.1989.12429544, consulted; older detailed literature audit retained, no assertion of a new comprehensive reread of every paper. Cyclotomic identities derived below; no external effective S-unit, Matveev, GRH or Artin hypothesis. Previous adjacent-cluster and changing-multiplier root arguments are inherited; the new part is signed binomial-factor rigidity, selective source activation, and explicit degree-independent common-scale and reciprocal-tail consequences for primitive packets.

## 1. Exact forest and local primitive order

Let N=2^a 5^e prod_(p in P)p, with a,e positive and P distinct ordinary primes outside {2,5}, satisfying
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.  (E)
Ordinary valuation one supplies every ordinary prime exactly once, by a source or an ordinary successor. Children are smaller than their parent; the ordinary forest is split by its two sources.

Use beta in {2,5}, gamma=7-beta, and let the relevant source exponent be n_host=b u, b a power of2 and u odd. For every d|u put n=b d. Then
beta^(n_host)+1 = prod_(d|u) Phi_(2 b d)(beta).
For a selected packet Q=Phi_(2n)(beta), or any product of distinct such packets, its ordinary closure is intrinsic, complete, and disjoint from the closure of the complementary factors. The ordinary roots are squarefree, and direct smooth factors are retained with their actual multiplicity. This follows from unique supply in E; a shared descendant or a source prime repeated across two factors would violate its ordinary valuation.

For a single primitive packet, every ordinary root p has ord_p(beta)=2n. Indeed p|beta^n+1, so half-order n0=ord_p(beta)/2 divides n with odd quotient. If n0<n, p also divides beta^n0+1, the product of packets at lower indices in this same dyadic layer. Thus p occurs both in Q and in another factor of the host source, contradicting squarefreeness. This elementary argument avoids appealing to an unconditional primitive-divisor classification that would have exceptions when p divides the index. Hence p>=2n+1 for every ordinary packet root. Empty ordinary packets are allowed; no claim that each packet has a primitive ordinary root if it has only a smooth factor.

Within any selected forest S, rows are
p_v+1=beta^h_v gamma^w_v prod_(children)p_u,
h_v=v_beta(p_v+1), w_v=v_gamma(p_v+1).
Let N_S=|S|, H=sum h, W=c+sum w, C=gamma^c be the direct cross factor. Then Q=C prod_roots p and Q F(S)=beta^H gamma^W. In binary N_S<=H; in five source N_S<=W (since each row consumes at least one dyadic unit). The rank argument below uses neither bound until forming the specialized costs.

## 2. General signed binomial source and selective activation

Assume that the selected actual source factor has an exact representation
Q=prod_(j in I)(1+beta^(e_j))^lambda_j,     (1)
where the e_j are DISTINCT positive integers, lambda_j are nonzero integers, negative exponents permitted, and Q=C prod p as above. Combine duplicate exponents and cancel zero net multiplicities before using the theorem. This includes all primitive packets and arbitrary products of packets via Mobius inversion. No common-upper-host assertion beyond E for the selected packet is made.

Choose r disjoint nonempty marked groups of vertices of S. Within group i the own height has common value t_i; its number of occurrences is g_i>=1. Independent marks have all g_i=1. Let H0 be the sum of all unmarked own heights; all cross heights and direct factor C are frozen.

For each marked group replace beta^t_i in its row multiplier by independent variable x_i. Recursively define f_v=(row multiplier) prod f_child-1. P=C prod_roots f_v. At the actual x_i it equals Q. Its degree in x_i <=g_i, since child subtrees are disjoint, and
||P||_1 <= 2^N_S beta^H0 gamma^W.
At each row, the absolute coefficient norm after subtracting1 is <=2 times the multiplier norm times child norms (the latter are >=1 because actual labels are positive). This proves the displayed norm by induction.

Choose ANY active subset T of I; freeze all source factors not in T at their actual values beta^e_j. Introduce a variable z_j for each j in T. Put
D=r+|T|>=1, M=sum_I |lambda_j|,
F=sum_(j notin T) |lambda_j| e_j,
J=H0+F+ceil(log_beta(2^(N_S+M) gamma^W))+2.
Here F is the frozen exponent cost, not an abundance factor; F(S) denotes abundance when needed.

Move the signed denominator to the left:
A(x,z)= P(x) prod_(lambda_j<0)(1+Z_j)^(-lambda_j)
          - prod_(lambda_j>0)(1+Z_j)^lambda_j,     (2)
where Z_j=z_j if active, and beta^e_j otherwise. This is an integer polynomial vanishing at the actual beta-power tuple, of degree at most g_i in x_i and |lambda_j| in z_j. Both products of binomial norms are bounded by 2^M beta^F, since for frozen j, 1+beta^e_j <=2 beta^e_j. Thus
||A||_1 <=2^(N_S+M+1) beta^(H0+F) gamma^W < beta^J.

**Theorem A.** Under (1)-(2), all active source exponents and marked own heights satisfy
max({e_j:j in T} union {t_i}) <= D^(D/2) J (prod_i g_i)(prod_(j in T)|lambda_j|).       (3)
This is an all-size inequality, not a statement that its residual cost is uniformly bounded. T may be chosen adaptively, even if I and the forest grow.

## 3. Adjacent cluster constraints and new signed-binomial rigidity

Write the actual exponent vector u=(t_i,e_j for j in T). Sort nonzero terms c_alpha beta^(alpha dot u) of A by their exponents, partition at gaps >=J. Each cluster sums exactly zero at beta: the first cluster has absolute sum < beta^(last exponent+J) while the remaining sum is a multiple of this integer, so it must be zero; iterate. Form a row alpha_next-alpha_prev for each pair adjacent within a cluster. At the actual exponent vector the RHS is an integer in [0,J-1]. These rows span all within-cluster differences.

Suppose the row matrix has nontrivial rational kernel. Clear denominators to obtain nonzero integer slopes s_l. Deform every variable v_l(t)=v_l(1)t^s_l for t>0. All monomial slopes in each zero cluster coincide, so (2) vanishes identically as a real Laurent polynomial in t. If any marked group slope is nonzero, choose a deepest changing row (its descendants all remain fixed) and reverse the direction if necessary so its slope is positive. At this row the deformed value is K t^s-1 with K>1,s>0. It has a zero at 0<t0<1. At every ancestor the value is -1 when that child is zero, and its value at t=1 is the actual positive prime. Continuity propagates a positive real zero to a true root. Then P=0 while the right side of (2) is strictly positive for t>0. Contradiction. This part of the deformation argument is inherited from unit-signature and previous direct-source rank.

It remains to exclude nonzero slopes ONLY on active source variables. P is now fixed and positive. Frozen binomials are fixed positive constants. A nontrivial constant-times-monomial identity between products on the two sides of signed factors would require matching their nonzero complex roots.

**Signed-binomial rigidity lemma (new extension).** Let e_j be distinct positive integers, lambda_j nonzero integers, and d_j signed integer slopes. If
prod_j(1+beta^e_j t^d_j)^lambda_j
is constant for all t>0, then all d_j=0.
In fact the same conclusion holds if the ratio is a constant times a power of t. Proof: discard slope0 factors. For d=-k<0 rewrite 1+beta^e t^-k=beta^e t^-k (1+beta^-e t^k); for positive d=k leave unchanged. The nonzero roots of an active factor lie at radius rho=beta^(-e/d), with arguments odd multiples of pi/|d|. Choose a factor with globally maximal k=|d| and consider its root rho exp(pi i/k). Any other factor vanishing there must have the same radius and k' an odd positive multiple of k. By maximality k'=k; radius equality then forces the same sign of d (because e>0) and the same e. But exponents e_j are distinct and each net signed multiplicity is on one side only. The root therefore cannot be canceled by any factor on the opposite side. Clearing Laurent monomials and using the identity principle for polynomials proves the contradiction. Multiplicities do not change this argument. This lemma needs no primality, nor distinct slopes, and handles arbitrary numbers of numerator and denominator factors.

Apply the lemma to the remaining source-only deformation in (2). All slopes zero, contradicting a nonzero kernel. Thus the adjacent difference matrix has FULL column rank D for arbitrary active subsets and grouped marks.

Take D independent rows. Their determinant is a nonzero integer, hence absolute value>=1. In marked columns entries have absolute value<=g_i; in active source columns <=|lambda_j|. Replace any column by the RHS (entries<J) in Cramer's rule. Hadamard on column norms gives (3), using all column bounds for convenience since each is >=1. One may omit the bound of the replaced column for a sharper coordinate estimate. This completes the effective rank proof. Unlike old signature counts or qualitative mixed concentration, no unknown heights of S-unit ratios occur; adjacent gaps themselves bound all RHS values.

## 4. Degree-independent common-scale bound

If all e_j=m s_j for positive integer m and distinct positive integers s_j, we can use ONE variable z=beta^m instead of independent source variables, substituting Z_j=z^s_j in (2), with no frozen factors. Degree in the source variable can be arbitrarily large; norm still bounded by the same expression at F=0, since substitution does not increase the l1 norm (coincidences can only cancel).

Use the adjacent clusters with dimension D'=r+1. The same full-rank proof applies: a nonzero slope on z alone would give nonzero slopes s_j d on the original distinct factors, forbidden by signed-binomial rigidity. When solving specifically for m, Cramer's numerator REPLACES the source column, so its potentially huge entries/degree do not enter the Hadamard bound. Hence
**m <= (r+1)^((r+1)/2) J0 prod_i g_i**,
where J0=H0+ceil(log_beta(2^(N_S+M) gamma^W))+2.
No assertion that the other coordinates have a degree-independent bound in this common-scale representation. This is the new degree-independent common-base consequence; comparison with previous common-scale compression: there is no approximation by common-scale marked heights, no residual offsets, and no dependence on the degree of the source cyclotomic polynomial. Cost still depends on the number of binomial factors M and on residual forest charge.

## 5. Primitive cyclotomic specialization and adaptive reciprocal budgets

For n=b d as in Section1 set R=rad(d), m=n/R, s=omega(R). The primitive packet has
Q=Phi_(2n)(beta)=Phi_(2R)(beta^m)
 =prod_(t|R)(1+beta^(n/t))^mu(t).       (4)
To derive this, beta^n+1 factors over all divisors d'|d of its odd part into Phi_(2b d')(beta), then Mobius inversion leaves the top packet. Only squarefree t occur, yielding (4). Thus I has M=2^s distinct positive exponents with multiplicity abs1. The formula includes R=1. Every ordinary root in this packet has order 2n, as proved in Section1.

For r independent selected vertices and all source factors active, (3) gives
n <= (r+2^s)^((r+2^s)/2) J0.
For the common scale, m <= (r+1)^((r+1)/2) J0.
For beta2, N_S<=H0+r, so replace J0 by
J=2H0+r+2^s+ceil(W log_2 5)+2.
For beta5, N_S<=W, so J0<=H0+ceil((2W+2^s)log_5 2)+2. Both parities and arbitrary local W retained. Grouped marks allowed with the product of group sizes, and source subsets/packet products by (3). In particular for every fixed number of marks and fixed radical prime count, all actual large primitive indices force a positive linear residual cost. Even at fixed R the repeated-prime-power factor m and dyadic part cannot escape with bounded residual cost.

**Adaptive freezing.** Activate only source factors corresponding to divisors t|R0 for some chosen divisor R0|R (always includes t=1, exponent n). Define k0=omega(R0), D=r+2^k0, C_D=ceil(D^(D/2)). Frozen cost is exactly
F=n[prod_(q|R)(1+1/q)-prod_(q|R0)(1+1/q)].
This follows by expanding the divisor reciprocal sums; signs do not enter the cost. Theorem A implies
**J0 >= n/C_D - F.**
For binary independent marks also
2H0+r+ceil(W log_2 5)+2 >= n/C_D - 2^s - F.      (5)
One can choose R0 after examining the actual radical; no bound on number or magnitude of omitted primes required for validity. A negative RHS is of course uninformative. This can be significantly stronger than activating all 2^s factors when their omitted reciprocal mass is small.

For example R=q a single odd prime, take R0=1, F=n/q and D=r+1. For one arbitrary marked vertex r=1, C_D=2, M=2, (5) becomes
**2H0+ceil(W log_2 5)+3 >= (1/2-1/q)n-2.**
Equivalently J (including M) >=(1/2-1/q)n. For q>=5 this is at least 3n/10 on J. For the case q=3 it remains n/6. This is an effective local necessary constraint, no conjectural squarefree or primitive-prime existence statement.

For arbitrary s>=1, choose R0=1, D=r+1 and A=ceil((r+1)^((r+1)/2)). Suppose the ACTUAL distinct radical primes obey sum_(q|R)1/q <=1/(16A). There is NO imposed cap on s. Then prod(1+1/q)-1 <=2 sum 1/q <=1/(8A), since the reciprocal sum<=1/16 and exp(x)<=1+2x on [0,1/16]. Also every q>=16A, hence 2^s/n<=prod_(q|R)(2/q)<=2/(16A)=1/(8A). Thus F+2^s<=n/(4A). By (5),
**2H0+r+ceil(W log_2 5)+2 >= 3n/(4A).**
In particular in this explicit large-prime reciprocal-tail regime the residual dyadic+five budget must grow linearly in n even if the number of distinct exponent prime factors is unbounded. There is no inference that every radical has such small reciprocal sum. More generally use (5) with a chosen small-prime core R0; it precisely quantifies the tradeoff between active dimension and frozen divisor mass. This extends previous full-source and odd-quotient rank method to each primitive factor and multiple grouped factors. Prior qualitative marked-mass/concentration theorems retained; no assertion of blanket numerical dominance, and cross-charge W itself may be large.

## 6. Relevance and unresolved quantifiers

Apply to top primitive packet d=u to get n=a or e itself; or to any divisor packet, which gives constraints at all multiplicative-order scales inside a single actual solution. Each inequality is valid without comparing two actual solutions, bounded transfer, bounded number of ordinary roots, depth, primality of the whole packet, or fixed source exponents. For any disjoint packet selection the underlying H0 and W budgets are additive, so all local necessary inequalities can be used simultaneously. The new method does not establish any uniform bound on remaining own heights, radical size, cross charge, or reciprocal tail, nor on actual packet complexity. Both general bounded-X and unbounded-X H2 escape branches remain. In particular the positive residual lower bounds cannot by themselves contradict the total a/e budget. H2 is unproved, no absolute a/e/X cap, no percentage increase, no official submission/assignment/lease/old-repository/automation change.

## 7. Executed exact regressions

Primary V8 BigInt audit twice identical: 44 host inputs (9 ordinary-admissible), 90 primitive packets (60 locally admissible, not necessarily full host admissible), 90 Mobius product evaluations/44 total factorization checks, 18 actual host primitive-order checks (including known-E repetitions), 6 grouped-packet controls, 628 exact rank systems (251 all-active,157 selective,220 common-scale; 64 grouped marks), all full rank, 628 zero clusters, 2229 adjacent rows,1196 height inequalities. 9000 synthetic signed Laurent product controls incl 8875 nonconstant-slope profiles and exact unmatched-root witnesses, zero contrary profiles. Three genuine full E (a,e)=(2,1),(6,1),(18,4), all outside H2, 9 actual packet controls including empty ordinary source. No H2 witness. Primary script commit f6c9f7b6049fd30a548bef9bb2b430f311f8612f blob436931d57b0a7def6c41748f82363551d1818ec9; output commit96b65a91cda14d36b822f83fabedfef8dc4687cd blob1c7d824f20c820f1da1ab7375b28e84c30d02993; exact immutable readbacks.

Separate independent exact rational/integer audit twice identical:2200 distinct prime sets with full and selective divisor-sum checks,1519 small-reciprocal triggers/4557 threshold inequalities,9997 nontrivial maximal-slope root witnesses/21710 opposite-binomial checks. No independent common-scale rank systems (recorded as zero; common-scale checks in primary). Independent script commit8815d2ce10488c7750b3838068f70f62ae6ccad1 blob652b07e57f93b332b67ffbe34fac64682d4f6344, output commita45fa22aeae7255740858c2085806986af7e7249 blob6d959821e5f1278f2d16b5344296f3db3ee64519; exact readbacks. Counts overlap; synthetic arithmetic not asserted actual prime forests. Finite regressions supplement the symbolic proof, never replace it. No fresh Lean/kernel/axiom or official checker run.
