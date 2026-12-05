# Aggregate mass of prime roots with bounded one-parameter polynomial templates
2026-12-05 JST. M: paper deduction from Corvaja--Zannier's established algebraic gcd theorem; C: executed exact arithmetic regressions; O: original H2 remains open. Start LEDGER 5a78bb0d217dde0c5e5d9283a11e39b23eb36dc0; exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW read. Compared prior polynomial-top-packet (4908767fff61900aa10701c938755bd113c1a120, ledger statements), weighted-order-mass, moving-gcd-cross-charge, mixed-mark-moving-gcd, all-denominator and related leaf/affine/root budgets. Prior polynomial-top-packet supplied individual square-root bounds and conditional aggregate caps under an oddpart/dyadic restriction. This report instead obtains an aggregate o(n) bound without an order-congruence or exponent-factorization restriction, including bounded prime-value cofactors and both bases. No complete archival reproof or claim of literature-wide priority.

## 1. Fixed polynomial-family theorem (no perfection assumption)

Fix a rational prime beta (in our application 2 or 5), a finite set of nonconstant polynomials P in Z[X], each with a positive real root, and a positive integer C. For each n>=1 let R_n be the set of DISTINCT odd primes p different from beta such that
  p | beta^n+1,
  c p = P(beta^h) for some P in the fixed family, integers 1<=c<=C and h>=0.
Then
  sum_(p in R_n) ln p = o(n).                              (1)
The set can include 5 or 3 without harm; for exact FiveSupport E the ordinary primes exclude both 2 and 5. No restriction on h/n, the number of such primes, their exact multiplicative orders, the dyadic part of n, or the odd part of n is needed. In particular the result is NOT obtained by summing per-prime o(n) bounds over an unbounded number of roots.

### 1.1. Reduction to primitive irreducible P

For each fixed P write it as its signed integer content times a product of primitive irreducible nonconstant integral factors, with repetitions. For sufficiently large h every such factor has absolute value >C at beta^h. If there are at least two factors, the equality c p=P(beta^h) is impossible: at least one factor not containing the prime p would divide c, contrary to its absolute value >C. This argument also applies to repeated factors; the p-adic multiplicity in cp is one once p>C, and all small p can be discarded at bounded cost. The finitely many small h yield only finitely many p independently of n. If P has only one irreducible factor up to scalar, absorb its content into c, outside the finite set of primes dividing the content, and use positive leading coefficient (negative leading coefficient cannot give positive cp at arbitrarily large beta^h). Thus it suffices to treat finitely many primitive irreducible integral P with positive leading coefficient and a positive real root, and 1<=c<=C. Each such P has nonzero constant term since X itself has no positive real root.

### 1.2. The multiplicatively dependent case is bounded explicitly

Let alpha be any algebraic root of a primitive irreducible P. If alpha and beta are multiplicatively dependent then a relation alpha^m=beta^r with integers m!=0,r holds. Applying an embedding taking alpha to the positive real root of P gives that root equal to beta^(s/d), with d>=1, s integral, gcd(d,|s|)=1 (s=0 means d=1). The binomial X^d-beta^s is irreducible over Q: any monic rational factor of degree l has all roots of absolute value beta^(s/d), so its rational constant term has absolute value beta^(sl/d). For s!=0 this forces d|l; for s=0 the degree is already one. Consequently the primitive positive-leading P must be
  P(X)=beta^max(-s,0) X^d - beta^max(s,0).
If c p=P(beta^h)>0, then t=dh-s>0 and
  c' p=beta^t-1,
where c'=c/beta^max(s,0) is a positive integer <=C, since p!=beta. The divisibility p|beta^n+1 and p odd force ord_p(beta) even, hence t even. The factorization (beta^(t/2)-1)(beta^(t/2)+1)=c'p has factors with gcd dividing 2. At least one factor does not contain p and divides c'. Thus beta^(t/2)-1<=C and
  p <= beta^t-1 <= (C+1)^2-1.                              (2)
All dependent irreducible templates together contribute only O_C(1) to the logarithmic mass, even if h varies arbitrarily. This classification also handles rational powers with negative exponents. The positive-real-root hypothesis is essential for this particular argument; e.g. X+1 has a dependent root -1 and does not admit this reduction.

### 1.3. Aggregate gcd for the remaining irreducible polynomials

For every remaining P, every algebraic root alpha is multiplicatively independent of beta. Fix a number field K containing all the roots of all those finitely many polynomials. Let S consist of all archimedean places and finitely many finite places, including places above beta, primes dividing the leading/constant coefficients, denominators/nonunit primes of the roots, and ramified rational primes. Then beta and all alpha are S-units, each alpha nonzero. At every rational prime p outside this fixed bad set, each place over p has integral roots and unit leading coefficient. If p divides beta^n+1 and P(beta^h), reduction of the factorization P(X)=a prod_alpha(X-alpha) modulo that place shows that some alpha satisfies alpha=beta^h in the residue field. In particular
  beta^(2n)-1 = alpha^(2n)-1 = 0 mod that place.
This is why there is a common gcd INDEPENDENT OF h.

Write lgcd_outS for the generalized logarithmic gcd with the absolute normalization (sum over non-S places of the minimum of the local nonnegative logarithmic divisibility heights). At each good unramified rational p, for every place over p one of the alpha gives valuation at least one. Summing their nonnegative contributions over all alpha and places over p yields at least ln p, because the normalized local-degree weights sum to one at p. Hence, for the product of all distinct admitted p,
  sum_(p in R_n) ln p <= O_(P,C)(1)
       + sum_(all independent alpha) lgcd_outS(beta^(2n)-1,alpha^(2n)-1).
The finite discarded prime set contributes only a fixed sum since we count distinct p.

Use Corvaja--Zannier, *A lower bound for the height of a rational function at S-unit points*, Monatsh. Math. 144 (2005), 203--224, Corollary 1, DOI https://doi.org/10.1007/s00605-004-0273-0. Verified its precise algebraic gcd formulation in Bartolome--Bilu--Luca, *On the exponential local-global principle*, Acta Arith. 159.2 (2013), 101--112, Theorem 2.2, printed p.103 (PDF page index 2, actual page image and extracted statement checked), DOI https://doi.org/10.4064/aa159-2-1, PDF https://www.impan.pl/shop/en/publication/transaction/download/product/82332. For fixed multiplicatively independent algebraic units in a fixed finitely generated multiplicative group, it implies lgcd_outS(beta^(2n)-1,alpha^(2n)-1)=o(n): apply the theorem to beta^(2n),alpha^(2n), whose heights are O(n). Each pair is multiplicatively independent, so its stated condition is met; no genericity hypothesis on the evaluation exponents h is needed. There are finitely many alpha. This proves (1). No effective convergence rate or explicit threshold is claimed.

An equivalent useful finite arithmetic certificate at a fixed n is that all prime values of a given P in this family, with arbitrary different h, divide the common resultant Res(P,X^(2n)-1) (possibly zero for a dependent polynomial). Their DISTINCT prime product divides gcd(beta^n+1,Res(P,X^(2n)-1)), without requiring the source itself squarefree. For independent P this resultant is nonzero. The algebraic gcd theorem, not a height bound for the resultant alone, gives the asymptotic little-o.

## 2. Application to complete ordinary prime trees, bounded lattice residual and degree

Assume exact E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
a,e>=1, distinct ordinary primes outside {2,5}. Every ordinary prime has a unique incoming supplier; children strictly decrease. Let beta in {2,5}, gamma=7-beta. Take any collection of disjoint actual complete ordinary-root trees with roots dividing beta^n+1 (n need not equal the host exponent or the exact half-order). For any one tree write h_v=v_beta(p_v+1), w_v=v_gamma(p_v+1), so h_v+w_v>=1. Fix integers B,D>=0. Call a root tree admissible for this paragraph if there exist a positive integer scale L and nonnegative integers j_v with signed integer offsets delta_v such that
  h_v=j_v L+delta_v,
  sum_v (|delta_v|+w_v)<=B,
  J=sum_v j_v<=D.                                           (3)
The scale L and all the representations may be chosen independently in each tree and in each solution. No cap on the number of root trees is assumed. We do NOT assert every actual tree has such a representation with fixed B,D.

Recursively define
  f_v(Z)=beta^delta_v gamma^w_v Z^j_v prod_child f_child(Z)-1.
Then f_v(beta^L)=p_v. Clear powers beta^E_v where E_v=sum_subtree max(0,-delta). With P_v=beta^E_v f_v the integral recursion is
  P_v=beta^max(0,delta_v) gamma^w_v Z^j_v prod_child P_child - beta^E_v.
If J=0 in a tree, exact tree cancellation gives p<=5^B, so all such labels contribute a bounded sum. Otherwise the root polynomial P has degree J, because every nonconstant leading coefficient is positive and constant subtrees have actual positive values. A deepest positive mark has constant descendants, negative value of f_v at zero and positive value at beta^L. Its positive real zero propagates to each ancestor by the intermediate value theorem: the ancestor is -1 at a zero of the child and positive at beta^L. Thus P has a positive real root. The vertex count N<=B+J, since a vertex with j=0 consumes at least one unit in |delta|+w, and each other vertex consumes at least one unit in J. By induction the coefficient norm is at most 2^N beta^sum|delta| gamma^sum w<=2^(B+D)5^B. The cleared denominator beta^E<=5^B. Consequently the fixed bounds B,D place all these root polynomials in a FINITE family, and
  beta^E p=P(beta^L).
Applying (1) gives
  sum_(all roots admitting (3)) ln p = o_(B,D)(n).           (4)
This is uniform in choices of scale and forest and valid for either source, all parities, and arbitrary root multiplicity (distinct labels). It handles signed offsets; no assumption on a positive proportion of the source being controlled. When a tree has a single dominant own-base site with bounded sum of all other own-base charges and all cross charges, take L=h at that site and j=1 there, so it is a special case with D=1.

## 3. Charge-mass and packet consequences

For any set of disjoint complete root trees their exact cancellation yields
  prod_roots p * F(union) = beta^sum h gamma^sum w,
and 1<=F(union)<2. Combining (4) with this identity shows that BOTH own and cross charges in the trees admitting (3) have sum o_(B,D)(n), not just their log root mass.

In particular, for the whole binary source at a->infinity and fixed B,D, all but o(a) of its combined logarithmic charge lies in trees that fail (3) for EVERY choice of L and marks with those bounds. The ordinary root product is (2^a+1)/5^v5(2^a+1), and the direct valuation is <=2 in exact E by the inherited 41/101 collision. Thus its log mass is a ln 2+O(1). For the whole five source at e->infinity the analogous ordinary product is (5^e+1)/2 with log mass e ln 5+O(1). If a genuine odd quotient (beta^n+1)/(beta^(n/q)+1), q>=3 odd, accounts for a subsource, its ordinary root mass is >=(2/3)n ln beta-O(1). Therefore any such escaping quotient must have asymptotically all of its logarithmic charge outside the fixed-template class. The same statement holds for an arbitrary collection whose root-product log mass is >=delta n for fixed delta>0.

Consequently a fixed B,D bound on the representations (3) for even a fixed positive fraction of the log mass of an entire source or any of these large packets would imply an absolute upper bound on its n in that class, without an assumed bound on X, number of roots, leaf count, dyadic part or odd part. The resulting cutoff is qualitative. This removes the polynomial-top-packet proof's additional oddpart-size requirement for this particular fixed-template/positive-linear-mass domain and permits both sources, bounded cofactors and signed offsets. It does not yield its conclusion for a primitive packet whose degree/n tends to zero: (4) need not be o(degree). However (4) on the full source implies that, for any fixed delta>0, the sum of degrees of primitive packets in which the template class accounts for at least delta of the ordinary log root mass is o(n), since the ordinary packet masses differ from degree times ln beta by O(1) each and tau(n_odd)=o(n) by the elementary divisor bound. This is an aggregate assertion even when that degree/n ratio tends to zero.

Original H2 remains open. It is not proved that any actual source must have a positive fraction of its mass in bounded templates. Diffuse forests with ever-growing residual, unbounded degree, or incompatible own-base scales within individual trees remain. The result does NOT assert a bound on a,e,X, nor give a fixed bound for every possible choice of B,D. The next obstruction is to control the genuine high-complexity mass, rather than assume it is absent. No completion-percentage increase.

## 4. Verification and scope

Primary audit.mjs executed twice with identical exact BigInt output:147 dependent binomial prime-value profiles,468 admitted source divisibilities (468 even-exponent checks),180 polynomial values,64 prime-value/cofactor profiles,141 source hits across n,640 quotient-ring multiplication-determinant resultants and640 aggregate divisibility checks,500 synthetic complete integer trees,500 exact polynomial encodings and budget bounds,412 positive-root bracket tests,276 nontrivial denominator clearings. Six multi-root fixture rows recorded. The synthetic integer trees need not be prime or distinct, and the small prime-value examples are not asserted to be solutions of E/H2. Independent independent.mjs uses Newton power sums and elementary symmetric functions of powers of algebraic roots, rather than quotient-ring multiplication matrices or Bareiss elimination, and verifies 640 common resultant-divisibility rows; all seven common count fields and the six fixture rows match the primary run. Both independent runs identical. All four scripts/outputs exact remote readback. Neither finite implementation is a proof of Corvaja--Zannier or the asymptotic assertion. No Lean kernel acceptance or formalization of the external result this turn. No official checker/submission, role/lease/beat/note or old-repository operation.
