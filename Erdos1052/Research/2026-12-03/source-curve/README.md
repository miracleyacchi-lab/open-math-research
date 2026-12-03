# Erdős 1052 — global two-source algebraic-curve exclusion and coefficient-height barrier

2026-12-03 JST. Research note: mathematical proof using Matveev (M); exact arithmetic regression (C); uncompiled Lean arithmetic candidate (P). **Original H2 remains open.** No GitHub API/fetch/push/PR/remote-ledger operations. The stored 2026-12-03 asymmetric affine-ray report and 2026-12-01 source-specific vertex-count report were consulted. The result below uses the earlier exact source identities but does not assume a fixed seed, a bound on leaf count, number of paths, or degree of branching. Literature-wide and concurrent priority unverified.

## 1. Exact setting

Let positive integers a,e and finite set P of distinct primes excluding 2,5 satisfy

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1) 5^e prod_P p.       (E)

Ordinary primes have unique supply by (E); edges from p to ordinary prime divisors of p+1 strictly decrease. Every component belongs to precisely one source forest D2 or D5 (roots are factors of 2^a+1 or 5^e+1, respectively). The 2-adic valuation of 5^e+1 is exactly 1. Define

    w0 = v5(2^a+1), X = w0 + sum_D2 v5(p+1),
    Y = sum_D5 v2(p+1),
    U = prod_D2 (1+1/p), V = prod_D5 (1+1/p),
    Z = 5^X/2^Y, W = 2/Z.

Telescope within the two forests and use the global valuation budgets to get

    U(1+2^-a) = Z, V(1+5^-e) = W, ZW=2,
    X<=e, Y<=a, |D5|<=Y.

Consequently 1<Z,W<2; 1<=U,V<2; UV<2. In particular X,Y>=1, 2X<=Y<3X (since 4^X<=5^X and 2^Y<5^X<2^(Y+1)). Also

    0 < Z-U < 4*5^-X,  0 < W-V < 2*5^-X.             (1)

Indeed 2^-a<=2^-Y<2*5^-X, 5^-e<=5^-X, Z-U=U*2^-a, W-V=V*5^-e. The transfer identities are prior results, not counted as new theorems.

## 2. Main theorem: coefficient-height barrier, without any forest-size bound

Let G in Z[u,v] be a nonzero polynomial of total degree at most d>=1, height H=max absolute coefficient >=1. Assume G(U,V)=0 and G is not divisible by uv-2. Then

    X log 5 <= C_d (1+log H)(1+log(3X)),              (2)
    C_d = 10^15 (2d+1)^8.

This is an effective but intentionally conservative uniform bound. In particular fixed d and subcritical log H=o(X/log X) cannot yield such relations along any sequence X->infinity.

### Proof

Put M=2^d(d+1)^2 H and Q(z)=z^d G(z,2/z). Q is an integer polynomial of degree <=2d and coefficient l1 norm <=M. It is nonzero: repeatedly reduce u^i v^j with i,j>0 by uv-2, leaving a sum of pure u terms, pure v terms, and a constant. Its specialization is a Laurent polynomial with distinct powers; if zero, the remainder is zero and uv-2 divides G.

For every monomial u^i v^j (i+j<=d), the partial derivatives on [1,2]^2 are bounded by d*2^(d-1). By (1) and G(U,V)=0,

    |Q(Z)| <= 3d*2^d*M*5^-X.                          (3)

If Q(Z)=0, remove all zero roots (powers of z). Since Z=5^X/2^Y is reduced, its numerator 5^X divides the remaining nonzero constant coefficient by the rational root theorem. Therefore X log 5<=log M, which implies (2).

Otherwise let alpha range over the complex roots of Q with multiplicities, n=deg Q<=2d. If n=0 then |Q(Z)|>=1 and (3) already gives the bound. For n>0 put L=2 log(2M)>1. Each root has logarithmic absolute height <=L: its primitive minimal polynomial divides Q over Z by Gauss's lemma, so its leading coefficient is <=M in absolute value, and all conjugates are roots of Q of modulus <=1+M by Cauchy's root bound. The height definition yields the claim.

* If alpha is real in [1/2,3], alpha!=Z. Apply the real multiplicative form of Matveev to 5,2,alpha, with exponents X,-Y,-1, dropping alpha=1 if necessary. Degree D<=2d, B=3X, and valid height parameters 2D,D,2DL. The quoted constant 1.4*30^6*3^4.5 is <2.5*10^11. With 1+log D<=D, and |Z-alpha|=alpha*|5^X 2^-Y alpha^-1-1|, we obtain

      |Z-alpha| >= exp(-2*10^12*(2d)^6*L*(1+log(3X))).

  The factor alpha>=1/2 and the two-logarithm case are covered by the displayed enlarged constant.
* If alpha is real outside [1/2,3], its distance to Z in (1,2) is at least 1/2.
* If alpha is nonreal, beta=alpha-conj(alpha) is nonzero of degree <=n^2 and h(beta)<=2L+log 2. The elementary height inequality |beta|>=exp(-deg(beta)*h(beta)) follows from the definition applied to 1/beta, whose height equals h(beta). Hence |Z-alpha|>=|Im alpha|=|beta|/2>=exp(-4(n+1)^2 L), stronger than the real-root bound above.

Multiply the bounds for all roots (leading coefficient a nonzero integer, magnitude >=1):

    |Q(Z)| >= exp(-2*10^12*(2d)^7*L*(1+log(3X))).    (4)

Compare (3) and (4):

    X log 5 <= log(3d*2^d*M)
               + 2*10^12*(2d)^7*L*(1+log(3X)).

For d>=1,H>=1, both log(3d*2^d*M) and L are at most 8(d+1)(1+log H). The stated C_d dominates the resulting coefficient. QED. This is a symbolic proof for arbitrary X, not a finite search. It also provides a quantitative avoidance result for a fixed curve, except in the rational-root case (where X is bounded separately).

## 3. Consequences: effective e bound for any fixed nonzero polynomial relation

Given any fixed nonzero G, first remove all factors uv-2; UV<2 ensures the remaining factor still vanishes. If it is constant, no solutions satisfy G. Otherwise (2) bounds X effectively: X/(1+log(3X)) is increasing for X>=1 and tends to infinity. A terminating upper-bound search is therefore available. Then Y<3X is bounded.

Here is an independent elementary proof that bounded X bounds e, to avoid relying on any earlier transcendence estimate. For each finite possible pair X,Y put R=2^(Y+1)/5^X in (1,2). The exact identity is V=R/(1+5^-e). The denominator of R is divisible by 5 while the denominator of every finite ordinary-prime product F(S) is coprime to 5. For a finite set S of k distinct ordinary primes with F(S)<R, define

    delta_0=R-1,
    m_k=ceil(2R/delta_(k-1)),
    delta_k=min(delta_(k-1)/2, 1/(5^X*m_k^k)).

Claim R-F(S)>=delta_k. Induct by removing the largest prime p. For p>=m_k, induction gives F(S)<=R-delta_(k-1)+R/p<=R-delta_(k-1)/2. Otherwise the denominator of F(S) is at most m_k^k, and the nonzero rational difference is at least 1/(5^X*m_k^k). Base k=0 is equality. As |D5|<=Y and delta decreases, we have

    0<delta_Y <= R-V=R/(5^e+1),
    5^e+1 <= R/delta_Y.

Taking a maximum over the finitely many transfer pairs proves an effective upper bound for e in every family with a fixed nonzero G(U,V)=0. This includes all source-forest geometries, unlike the earlier fixed-seed one-parameter polynomial dependence condition.

## 4. Effective a bound except horizontal degeneracy

The telescoping expressions in lowest terms are U=N2/R2, V=N5/R5 with smooth numerators N2,N5 and ordinary root denominators

    R2=(2^a+1)/5^w0, R5=(5^e+1)/2.

In particular gcd(N2,R2)=gcd(N5,R5)=1. Use the prior verified lemma w0<=2 for (E). Given G of degree <=d and height H, if G(u,V) is not identically zero, multiply by R5^d to obtain a nonzero integer polynomial in u. Its actual leading coefficient (after all vanishing coefficients removed) has absolute value <=(d+1)H*2^d*R5^d. The rational root U forces R2 to divide that coefficient. Consequently

    2^a < 25*(d+1)*H*2^d*5^(de).                     (5)

Together with Section 3 this gives a computable uniform a bound for every fixed curve without a horizontal component at an admissible V. In particular it holds if G has no factor v-c with rational c. If G(u,V) is identically zero, any nonzero coefficient polynomial in v has rational root V; by the rational root theorem R5<=H, directly bounding e, but this does not bound a. The horizontal exceptional case is important and cannot be dropped. For each given fixed G the exceptional V are finitely many rational numbers and the exceptional e can be effectively enumerated. No claim that a is bounded in those exceptional fixed-e classes.

## 5. Scope and remaining H2 obstruction

For any fixed degree d, every reduced (not divisible by uv-2) integer polynomial relation of an actual solution must satisfy (2). Thus unbounded-transfer solutions cannot all be described by finitely many fixed algebraic curves. If an independently proved algebraic relation with no admissible horizontal component were obtained for every actual H2 solution (or for one full remaining branch), (2)-(5) would close that class. Nothing in (E) currently supplies such a relation. In particular approximate proximity to uv=2 does NOT give an exact polynomial relation. A divergent-a sequence with bounded e and bounded X remains possible as far as this argument is concerned; an unbounded-e sequence with unbounded coefficient complexity also remains open. Neither existence of such sequences nor a counterexample to H2 is asserted.

## 6. Verification and references

`python audit.py` uses only the Python standard library, exact integer and Fraction arithmetic. Three known balances, 1400 polynomial perturbations, 1400 hyperbola specialization identities, 1400 division identities, 200 rational-root controls, and 351 finite gap checks passed. These are regression checks; synthetic transfer points are not actual solutions. Matveev and the uniform algebraic proof are not established by the finite tests. `SourceCurveArithmetic.lean` contains standalone elementary arithmetic candidates, with no `sorry` or added axioms, not a formalization of Matveev, forests, or the original H2. Lean/lake unavailable; kernel acceptance and axiom audit not executed.

- E. M. Matveev, An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II, Izv. Math. 64 (2000), 1217–1269. DOI https://doi.org/10.1070/IM2000v064n06ABEH000314.
- G.-H. Jeong and P.-S. Park, Math. Commun. 30 (2025), 171–177, p. 172, Theorem 2 and height definitions (verified from page image), https://hrcak.srce.hr/en/file/485505.
- J.-H. Evertse, Linear forms in logarithms, April 2011, Theorem 1.5 / Corollary 1.6 (verified from page image), https://pub.math.leidenuniv.nl/~evertsejh/dio2011-linforms.pdf.
- Original target (stored identifier): Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Pinned source/parent identifiers from saved report: b4cacd7f1dd8fc29de375938c713eb77fdb3a623 / bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. Problem page https://www.erdosproblems.com/1052.
