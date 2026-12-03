# Erdős 1052 — asymmetric affine rays and algebraic error separation

2026-12-03 JST. M = mathematical proof with published transcendence results; C = exact arithmetic controls; P = uncompiled Lean arithmetic candidates; O = open. The original H2 absolute upper bound is NOT established.

## 0. Scope and prior inputs

No GitHub API, git fetch/push, PR, or remote ledger operation was performed. Local prior `erdos1052_affine_ray_separation_20261203` README, all nine SHA256SUMS entries, and its full RUN.sh were checked (replay marker ALL_AFFINE_RAY_SEPARATION_CONTROLS_REPRODUCED). Those earlier results are inputs, not new counts. Original target remains `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, last saved exact definition blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Current remote/concurrent novelty is unverified.

We strengthen the prior near-synchronization results by removing bounded differences between cumulative exponents. A second result handles exact polynomial relations among normalized errors with both sources active, including one ray per source and arbitrary exponent spreads. These are new structural finiteness statements, not an unconditional bound and not a numerical proof by enumeration.

## 1. Exact normalization with arbitrary cumulative exponents

Use positive unitary-perfect balance with n=2^a 5^e product(p in P)p, ordinary distinct primes P excluding 2,5. Unique supply gives the two complete disjoint forests D2,D5. For p in P, p+1=2^h 5^t product(children), h>=1,t>=0. The source and valuation identities are

    2^a+1 = 5^w product(binary source roots), w=v5(2^a+1),
    5^e+1 = 2 product(five source roots),
    a=sum_P h, e=w+sum_P t.

Fix a seed forest with assigned sources, fixed w, and k>=2 designated seed roots c_i>=3. Append only a finite unary chain to each designated root, possibly empty; no other additions, changes, or merges. Every chain endpoint is a true source root and all other roots are unchanged. This is a hypothesis on actual finite solutions, not something implied by pointwise convergence alone. Let I2,I5 partition the designated paths by source. For path i write H_i,T_i for its appended valuation totals, B_i=2^H_i 5^T_i, endpoint p_i=c_i B_i-A_i with 0<=A_i<B_i. The identity follows by induction: appending multiplier M=2^h 5^t replaces (B_i,A_i) by (MB_i,MA_i+1). Let x_i=A_i/B_i in [0,1), B=lcm(B_i)=2^max(H_i) 5^max(T_i), E_i=Bx_i integer. Define m=min B_i, Delta=max E_i-min E_i. There is NO assumption of bounded spreads in H_i or T_i.

With fixed positive constants C2=5^w product(other binary roots), C5=2 product(other five roots), a0=sum_seed h, e0=w+sum_seed t, we have exactly

    C2 product_(i in I2) p_i = 2^a+1,
    C5 product_(i in I5) p_i = 5^e+1,
    a=a0+sum H_i, e=e0+sum T_i.

Consequently

    product_i (c_i-x_i) = K (1+2^-a)(1+5^-e),
    K=2^a0 5^e0/(C2 C5)>0.                         (1)

Also for j=2,5 put P_j=product_(i in Ij) B_i. Then 2^a+1 is between C2 product_(I2)(c_i-1) times P2 and C2 product_(I2)c_i times P2, and likewise 5^e+1 for P5. In particular 2^-a=O(P2^-1) and 5^-e=O(P5^-1) if the corresponding product tends to infinity. All constants depend only on fixed seed data. This elementary normalization retains the different growth rates of all paths.

We consider two cases in the approximation theorem: (A) all growing paths are binary and e is fixed (thus I5 empty after fixing bounded paths); (B) each source has at least two growing paths. We require B_i->infinity for each designated path along the putative divergent sequence. Bounded paths can be frozen into the seed after a subsequence: bounded multiplier product has finitely many possible words, since M>=2 and each multiplier divides that product. This does not turn an arbitrary changing forest into fixed seed extensions. In A absorb the fixed (1+5^-e) into K. Write (1) as

    product_i(c_i-x_i) = K' (1+rho), rho>0, rho=O(m^-2).   (2)

For A, rho=2^-a and P2>=m^2. For B, rho=2^-a+5^-e+2^-a 5^-e and each product P_j>=m^2. This is the exact place where at least two growing paths in every nonfixed source is needed for the approximate theorem.

## 2. General linearization lemma (M, using Subspace Theorem)

Let B be a positive {2,5}-smooth integer tending to infinity, E_1,...,E_k integers, and theta_i fixed real algebraic numbers, with |E_i-theta_i B|<=C B^eta. Let fixed algebraic weights w_i be given, and let

    L = sum_i w_i(E_i-theta_i B).

Assume eta>=0, beta>(k-1)eta, |L|<=C B^-beta. Then, for all sufficiently large B in the family, L=0. No independence of 1,theta_i is required. (The same proof works for any fixed finite set of primes in the denominator.)

Proof. Suppose L is nonzero along an infinite subsequence of B->infinity. Begin with the primitive integer vector v=(B,E_1,...,E_k,1); primitive because of the last coordinate. Retain a subset I of the E coordinates; whenever eliminated, each removed E is expressed as a fixed rational linear combination of B, retained coordinates and 1, valid on the current infinite subsequence. Thus L remains a fixed algebraic linear form in v_I. If all coefficients of retained E coordinates are zero, L=cB+d tends to 0, which forces c=d=0 and contradicts L nonzero. If a coefficient of some E_i is nonzero, at the archimedean place choose the independent forms B, L, E_j-theta_j B for j in I minus {i}, and 1. They are independent by the nonzero E_i coefficient. At both finite places 2 and 5 use all coordinate forms B,E_j,1. Because these are integer coordinates and B is {2,5}-smooth, the product of their finite-place absolute values is at most 1/B. Hence the product of all chosen forms across the places is

    <= C' |L| B^((|I|-1)eta) <= C'' B^(-beta+(k-1)eta).

This exponent is strictly negative. Since E_j=theta_j B+O(B^eta), in our application eta<1 and the height of v_I is comparable to B (even if eta>=1 the height is bounded by a fixed power of B, so the argument still works). The fixed-form p-adic Subspace Theorem applies with exactly the dimension many independent forms at each place. It puts the primitive points in finitely many proper rational subspaces. On a further infinite subsequence obtain a fixed nontrivial rational homogeneous relation among B, retained E's, and 1. A relation involving only B and 1 is impossible since B->infinity. Solve for a retained E with nonzero coefficient and delete it. This reduces the dimension, and all the other approximation estimates remain valid because their coordinates are unchanged. After finitely many iterations L=0 is forced, contradiction. This proves the lemma, explicitly handling any rational relations among the algebraic limiting errors. No assertion of an effective height bound from the Subspace Theorem.

## 3. Algebraic limiting vectors and arbitrary denominator spreads (M)

Theorem A (approximation exclusion). Under (2), fix 0<=eta<1/(k+1), C>0 and a fixed real algebraic tuple (theta_1,...,theta_k) in [0,1]^k. There is no sequence of the stated prime-ended extensions with m->infinity and

    |x_i-theta_i| <= C B^(eta-1) for every i.          (3)

Proof. We first record a uniform lower bound used also in Theorem B. For every fixed algebraic theta_i, every epsilon>0, along a sequence of growing B_i and x_i->theta_i there is a positive constant c such that

    |x_i-theta_i| >= c B_i^(-1-epsilon)               (4)

for all sufficiently large B_i. For irrational theta_i this follows from Ridout's theorem for rational approximations with denominators supported on 2,5. In fact the reduced denominator q divides B_i, so |x_i-theta_i|>=q^(-1-epsilon)>=B_i^(-1-epsilon) except finitely many distinct approximating rationals; since convergence to an irrational, no fixed rational occurs arbitrarily far. For rational theta_i=u/v, distinct rationals satisfy |x_i-theta_i|>=1/(v B_i). Equality x_i=theta_i for unbounded B_i is impossible: then p_i=B_i(c_i-theta_i) would be an ordinary prime, so v2(p_i)=v5(p_i)=0 fixes H_i and T_i via the fixed positive rational c_i-theta_i. Hence B_i fixed. This deals with rational values, bounded H_i, and mixed charges without presuming fractions A_i/B_i reduced. Constants can be made common to finitely many i.

Choose epsilon in (0,1) sufficiently small that

    kappa=(1-eta)/(1+epsilon),
    2 kappa>1+(k-1)eta.

Such an epsilon exists because 1-(k+1)eta>0; e.g. epsilon=[1-(k+1)eta]/[2(1+(k-1)eta)]. By (3)-(4), m>=c' B^kappa. It follows from (2) that B rho=O(B^(1-2 kappa)). Taking limits in (2) gives K'=product_i d_i, d_i=c_i-theta_i>0. Set u_i=(x_i-theta_i)/d_i and L=sum_i(E_i-theta_i B)/d_i. Then

    product_i(1-u_i)=1+rho,
    |L| <= B rho + C'' B^(2eta-1).

Indeed the expansion of product_i(1-u_i) has first-order term -sum u_i; since k is fixed, all higher terms are O(B^(2eta-2)). Both exponents 1-2 kappa and 2eta-1 are strictly less than -(k-1)eta. Apply Section 2 to conclude L=0 for all sufficiently large points. Now the positive factors 1-u_i have arithmetic mean 1, hence their product is at most 1 by AM-GM. This contradicts rho>0. QED.

Theorem B (separation of normalized errors, without bounded valuation offsets). In either case A or B of Section 1, for every 0<=eta<1/(k+1) and every fixed C>0, a sequence with m->infinity cannot satisfy

    Delta=B(max x_i-min x_i)<=C B^eta.                (5)

In particular any such divergent sequence eventually has Delta>B^eta. More generally, fix rational numbers d'_i and positive rational lambda_i. The same conclusion holds when Delta is replaced by B times the spread of y_i=(x_i-d'_i)/lambda_i. This describes a neighborhood of a fixed rational affine line, not merely equal errors.

Proof. First use d'_i=0,lambda_i=1. With x=x_1, all x_i-x=O(B^(eta-1)). Equation (2) implies

    |product_i(c_i-x)-K'|=O(B^(eta-1)+m^-2).

The polynomial product_i(c_i-x) is strictly decreasing and has derivative bounded away from zero on [0,1], because c_i>=3. There is a unique root theta in [0,1] of product_i(c_i-theta)=K': existence follows by compactness along the putative sequence. It is algebraic since K' is fixed rational and the polynomial nonconstant. The mean value theorem now gives

    |x_i-theta|=O(B^(eta-1)+m^-2).

Apply (4) to an index with B_i=m. Because epsilon<1, the term O(m^-2) can be absorbed into the lower bound c m^(-1-epsilon) once m is large. Thus m>=c' B^kappa with the same choice of kappa as above. In particular m^-2=O(B^-2kappa)=O(B^(eta-1)). We now have (3) for theta_i=theta and can apply Theorem A.

For the more general affine line, take y=y_1, with x_i=d'_i+lambda_i y+O(B^(eta-1)). Pass to a subsequence on which the bounded y converges to theta. Then d'_i+lambda_i theta belongs to [0,1] for each i and product_i(c_i-d'_i-lambda_i theta)=K'. The polynomial in y has negative derivative at theta (all lambda_i>0 and all factors positive). In a fixed neighborhood of theta its derivative stays bounded away from zero. It is nonconstant and theta is algebraic. The same mean value argument gives |x_i-(d'_i+lambda_i theta)|=O(B^(eta-1)+m^-2). Each limiting coordinate is algebraic; apply (4) to the minimum denominator and absorb, then Theorem A. This covers arbitrary fixed positive rational slopes and offsets. A putative infinite countersequence always has the needed convergent subsequence, so the proof establishes exclusion without fixing a limit beforehand.

Comparison with the prior affine report: its fixed-e proof assumed bounded H_i-H_j,T_i-T_j, whereas B allows arbitrary spreads. Its both-source separation theorem also assumed bounded spreads and used Delta relative to min(U,V). In the present case of at least two growing paths on each source we instead use the stronger scale B and exponent 1/(k+1); we do not assert this improvement when either source has just one growing path. Theorem A additionally permits distinct algebraic limiting errors, rather than requiring one common limit. No assertion that all actual H2 paths have algebraic limiting errors or converge at (3).

## 4. Exact one-parameter polynomial dependence with both sources active (M, using ESS)

This result covers one path on either source and arbitrary cumulative exponent spreads. Suppose both source products P2,P5 tend to infinity in a fixed seed extension family. Let g_i(z) be fixed rational polynomials and suppose x_i=g_i(z) exactly for a common real parameter z, possibly varying from solution to solution. For each source assume at least one g_i is nonconstant; constant polynomials in the source may be included provided c_i-g_i is a nonzero constant. (If a whole source has constant g_i, ordinary primality fixes the B_i as in (4), so that source cannot grow.) Then the family cannot have a,e both tending to infinity.

Write H_j,T_j for total appended valuations of the paths on source j. Put Z=2^H5/5^T2>0, L2=P2^-1=2^-H2 5^-T2, L5=P5^-1=2^-H5 5^-T5. Dividing the exact source equations in Section 1 by their multiplier products yields

    F2(z)=A Z+L2,       F5(z)=D/Z+L5,
    F_j(z)=C_j product_(i in Ij)(c_i-g_i(z)),
    A=2^a0, D=5^e0.

Each F_j is a nonconstant rational polynomial. The actual c_i-x_i are bounded above and bounded away from 0. Thus Z stays in a fixed compact subinterval of (0,infinity) for all sufficiently large solutions, and L2,L5->0. Eliminate z using the ordered Sylvester resultant

    R(Z,L2,L5)=Res_z(F2(z)-A Z-L2, Z(F5(z)-L5)-D).

This is a fixed rational polynomial, vanishing on every actual solution. At L2=L5=0 it is not identically zero as a polynomial in Z: for nonzero Z a common complex root z must satisfy F2(z)F5(z)=AD. The latter is a nonconstant polynomial equation of degree deg F2+deg F5 and hence has finitely many roots. Each root specifies at most one Z through F2(z)=A Z. The leading coefficients in the resultant are nonzero at every Z!=0, so vanishing is equivalent to a common root there. Likewise for any fixed Z0!=0 the polynomial R(Z0,L2,L5) is not identically zero: fix L2, and vary L5 away from the finitely many values determined by the finitely many roots of F2(z)-A Z0-L2. Equivalently its leading coefficient as a polynomial in L5 is lc(F2)^deg(F5) (-Z0)^deg(F2), nonzero.

Expand R in distinct monomials with nonzero rational coefficients. Every variable Z,L2,L5 belongs to the fixed multiplicative group generated by 2 and 5. For each vanishing sum of monomials, partition its terms into disjoint minimal nonempty zero-sum blocks. There are finitely many partitions, and each block has >=2 terms. Divide each block by one of its terms and use the Evertse–Schlickewei–Schmidt finite-rank S-unit equation theorem (Theorem 1.1) on the resulting equation. Minimality ensures nondegeneracy: no nonempty proper subsum of terms in a block vanishes, including subsets of the other terms. Hence, on an infinite subsequence with fixed partition, ratios of terms within each block can all be fixed (only finitely many possible tuples, coefficients fixed). In particular a term with positive degree in L2 or L5, which tends to zero, cannot be in the same block as a term independent of L2,L5, whose magnitude is bounded above and away from zero since Z lies in a compact positive interval. The sum of the latter terms must vanish on its own. It is exactly R(Z,0,0)=0. As this nonzero polynomial has finitely many roots, pass to Z=Z0 fixed. Unique factorization of the rational 2^H5/5^T2 fixes H5,T2. Since both P2 and P5 diverge, H2,T5 both tend to infinity, and L2=5^-T2 2^-H2, L5=2^-H5 5^-T5.

Now expand the nonzero fixed polynomial R(Z0,L2,L5) in distinct nonzero terms after specialization and grouping. If it is a monomial it cannot vanish at positive L2,L5. Otherwise take a minimal vanishing block and apply the same ESS theorem to fix the ratio of two distinct terms on an infinite subsequence. Their exponent pairs (j,k) and (j',k') differ. The ratio is a fixed nonzero rational constant times 2^[-(j-j')H2] 5^[-(k-k')T5]. Comparing 2- and 5-valuations forces H2 or T5 to be fixed, contradiction. This completes the proof. It does not require bounded affine errors, bounded exponent spread, or an equality between intermediate multipliers; only the exact fixed polynomial parametrization is imposed. For the special case g_i(z)=d'_i+lambda_i z with lambda_i nonzero rational, the exact line condition covers any number of paths on each source. This proof also works for relaxed composite-ended equations if the nonconstant polynomials on both sides are supplied; ordinary primality is used only to justify discarding entirely constant growing sources and the exact forest setup.

## 5. External inputs and verification limits

- Ridout's theorem (1957), restricted denominators; Y. Bugeaud, *Quantitative versions of the Subspace Theorem and applications*, J. Théor. Nombres Bordeaux 23 (2011), 35–57, p. 37, theorem and (2.2), https://www.numdam.org/item/10.5802/jtnb.749.pdf (page 4 visually inspected). For q supported on a fixed finite set S, the product of |q|_p over S is 1/q, yielding the exponent 1+epsilon used in (4).
- J.-H. Evertse, *The p-adic Subspace Theorem*, May 2011, Theorem 1.1 (Schlickewei 1977), https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf (pp. 1 and 3 visually inspected). We use independent forms with algebraic coefficients at infinity and rational coordinate forms at finite places on primitive integer vectors. Explicit finite-place product estimate and dimension reduction are given in Section 2.
- J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in variables which lie in a multiplicative group*, Ann. Math. 155 (2002), 807–836, Theorem 1.1, https://arxiv.org/abs/math/0409604 (first two PDF pages visually inspected). The group is fixed <2,5>, or a fixed finite direct power of it, hence finite rank. Minimal zero-sum blocks ensure nondegeneracy at each application.

All are published theorem inputs, not verified Lean declarations. The existence of bounds in these structural classes is non-effective as presented; no numerical A is claimed.

Primary `audit.py`: 500 independently sampled chain tuples, 13,515 exact affine steps, 500 source normalizations and 500 scaled error vectors; 1,500 remainder bounds, 600 stationary products, 3,900 exponent-margin checks; ten symbolic ordered resultants and 20 nonzero-specialization checks. Synthetic affine labels and planted rational source constants are arithmetic examples, NOT genuine H2 solutions. `verify.py` (standard library only) independently constructs coefficient lists by convolution and evaluates ordered determinants using Fraction elimination: 500 evaluations, including 200 planted common roots, 20 leading/specialization checks; 2,243 suffix expansions, 1,350 source cross multiplications, 900 independent expansions, 900 stationary products, 899 independent exponent-margin checks. See JSON logs. RUN.sh reruns and compares both JSONs, checks all recorded SHA256SUMS. No finite control proves the external theorems or searches all possible prime forests.

`AsymmetricRayArithmetic.lean` contains only elementary candidate lemmas, no sorry or added axioms. Lean/lake unavailable, so uncompiled; new kernel-accepted declarations = 0. It is not a formalization of Sections 2–4, and must not be submitted as a proof of original H2.

## 6. Remaining obstruction (O)

These results do not bound the number of rays or show that a fixed seed-extension model represents all unbounded solutions. Even in a fixed seed with finitely many paths, distinct transcendental limits with large normalized differences, or slow convergence toward algebraic limits, remain. With a single growing path on one side and more on the other, approximate (not exact polynomial) dependence also remains outside Theorem B. We have no uniform bound on X, J, leaf count, number of changing vertices, or a. Original H2 remains unresolved; no unconditional branch closure or completion percentage claimed. Remote ledger/index pending entries are supplied, no assignment/lease/beat/note/official submission changes.
