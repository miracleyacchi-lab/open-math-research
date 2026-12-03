# Erdős 1052 — moving algebraic relations for the two normalized sources

2026-12-03 JST. M = mathematical proof using the published p-adic Subspace Theorem; C = executed exact arithmetic controls; P = uncompiled Lean arithmetic candidate; O = open. **The original H2 absolute upper bound has NOT been proved.**

## 0. Scope and prior records

No GitHub API, git fetch/push, PR or remote ledger operation was performed, in accordance with the current research workflow. The local previous `erdos1052_asymmetric_ray_20261203/RUN.sh` was executed: all nine SHA256SUMS entries passed, and both verification outputs matched byte-for-byte (`ALL_ASYMMETRIC_RAY_CONTROLS_REPRODUCED`). Prior results are inputs, not newly counted. The target is the original `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` (last saved exact target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8). Current concurrent novelty is unverified. We do not impose a seed forest, a bound on the number of rays, or a parametrization of their errors.

Theorem 1 below applies even to relaxed integer transfer triples, and therefore cannot by itself bound X. Theorem 2 additionally uses exact finite prime forests. Both are necessary arithmetic complexity bounds, not an H2 proof or a new unconditional closure of a parity branch.

## 1. Exact transfer and normalized source coordinates

Use the positive exact balance for n=2^a 5^e product(p in P)p with distinct ordinary primes P excluding 2,5. As in the earlier verified reductions, the unique-supply complete forests D2,D5 satisfy

    X = v5(2^a+1) + sum_(p in D2) v5(p+1),
    Y = sum_(p in D5) v2(p+1),
    a = sum_(p in P) v2(p+1),
    e = X + sum_(p in D5) v5(p+1).

Write F2=product_(p in D2)(1+1/p), F5=product_(p in D5)(1+1/p). The transfer equalities are

    (1+2^-a) F2 = 5^X/2^Y,
    (1+5^-e) F5 = 2^(Y+1)/5^X.

They imply 1<=X<=e, Y<=a, and 2^Y<5^X<2^(Y+1). In particular Y=floor(X log_2 5), and Y<3X. Set

    z=2^Y/5^X, U=1/F2, V=2/F5.

Then exactly

    U=z(1+2^-a) = (2^a+1)/(2^(a-Y)5^X),
    V=z^-1(1+5^-e) = (5^e+1)/(2^Y5^(e-X)).

Consequently 1/2<z<1, UV>1, U,V,z,z^-1 in (0,3), and

    max(|U-z|, |V-z^-1|) < 2*5^-X.                 (1)

The last estimate uses 2^-a<=2^-Y<2*5^-X and 5^-e<=5^-X. All of these identities/inequalities also hold if a,e,X,Y are just integer parameters satisfying the preceding transfer restrictions; no ordinary prime forest is needed for this part.

## 2. Eliminate the trivial hyperbola relation, with moving integer coefficients

For a nonzero P in Z[u,v], write H(P)=max absolute coefficient and deg(P) for total degree. Fix d>=1. Suppose deg(P)<=d, P(U,V)=0. Factor (uv-1) repeatedly in Z[u,v], giving

    P=(uv-1)^t Q, Q not divisible by uv-1, Q nonzero.

Since UV>1, Q(U,V)=0. We need a coefficient bound uniform even when P varies with the solution. Decompose by diagonal i-j:

    P(u,v)=sum_(l=-d)^d u^max(l,0) v^max(-l,0) P_l(uv).

Each P_l is an integer polynomial whose coefficients are a subset of those of P. Divisibility by uv-1 is equivalent to P_l(1)=0 for all l (distinct Laurent exponents l do not cancel). Dividing by s-1 along each diagonal is integer polynomial division; the new coefficients are negative partial sums of the old coefficients, hence bounded by (d+1)H(P). Total degree drops by two at each division. Thus t<=floor(d/2), and

    H(Q)<=(d+1)^t H(P)<= (d+1)^d H(P).

Let D=2d and define

    R(Z)=Z^d Q(Z,Z^-1)=sum_(j=0)^D c_j Z^j.

It is a NONZERO integer polynomial, by the diagonal criterion; H(R)<=(d+1)H(Q). On (0,3)^2 the total change of a monomial of degree <=d is bounded by d*3^(d-1) times the maximum coordinate change. There are at most binom(d+2,2) monomials. Using Q(U,V)=0 and (1),

    |R(z)| <= 2 binom(d+2,2) d 3^(d-1) H(Q) 5^-X.   (2)

Thus both H(R) and the coefficient of 5^-X on the right are O_d(H(P)). This handles P having an arbitrary multiplicity of uv-1, rather than assuming the limiting hyperbola is not a component of P.

## 3. Moving-coefficient separation (Theorem 1)

**For every d>=1, C>=1 and 0<delta<1/(2d+1), there exists X0(d,C,delta) such that for every transfer tuple with X>=X0, no nonzero integer polynomial P of degree <=d and H(P)<=C 5^(delta X) vanishes at (U,V).** The threshold is not numerically evaluated here. P may depend on the tuple; the polynomial need not be fixed. No bound on a,e other than their exact transfer lower bounds is needed.

Proof by contradiction. Suppose an infinite sequence with X->infinity and such polynomials. Apply Section 2. The supports of R lie in the fixed set {0,...,D}, so pass to a subsequence on which its nonempty support I is fixed, of size m. For m=1, |R(z)|>=2^-D (the nonzero coefficient is an integer), which contradicts (2) because delta<1. Thus m>=2.

Define integer coordinates (one per j in I, all nonzero)

    w_j = c_j 2^(jY) 5^((D-j)X),
    sum_j w_j = 5^(DX) R(z).

At the real place use the linear form sum_j w_j and all coordinate forms except a fixed one, w_j0. These m forms are linearly independent. At each of the places 2 and 5 use the m coordinate forms, also independent. Every form is fixed with rational coefficients: all the moving coefficients c_j are included inside the integer vector, not inside the linear forms.

The product across these three places satisfies

    Pi(w) := |sum w_j| product_(j!=j0)|w_j|
              * product_j |w_j|_2 |w_j|_5
           <= 2^D |R(z)| H(R)^(m-1)
           <= C_d' H(P)^m 5^-X
           <= C_d'' 5^(-(1-m delta)X).               (3)

For the first inequality, use 1/2<z<1, |w_j|=|c_j|5^(DX)z^j, and |w_j|_2|w_j|_5 <= 2^(-jY)5^(-(D-j)X) = 5^(-DX) z^-j. For primitive normalization w'=w/g with g=gcd_j |w_j|, the homogeneous product scales by (g |g|_2 |g|_5)^(-m)<=1, since g |g|_2 |g|_5 is the positive integer part of g coprime to 10. Thus Pi(w')<=Pi(w). Also ||w'||_infty<=||w||_infty<=C_d''' 5^((D+delta)X). Since 1-m delta>=1-(2d+1)delta>0, choose any fixed 0<epsilon<(1-m delta)/(D+delta). Equation (3) gives Pi(w')<=C_* ||w'||^(-epsilon). The p-adic Subspace Theorem applies to primitive integer vectors, with exactly m independent forms at each place. It puts these vectors in a finite union of proper rational linear subspaces. On a further infinite subsequence, there is a fixed nontrivial integer relation

    sum_(j in I) b_j w'_j = 0,

and hence sum b_j w_j=0. The b_j are FIXED integers, not moving coefficients. Let j* be the largest index with b_j!=0. For sufficiently large X,

    v5(b_j* c_j*) <= v5(b_j*) + log_5 |c_j*| < X,

because |c_j*|<=C_d 5^(delta X) and delta<1. Thus the term b_j* w_j* has 5-adic valuation strictly less than (D-j*+1)X. Every other nonzero term has j<j* and valuation at least (D-j*+1)X. A sum with a unique minimal 5-adic valuation cannot vanish. This contradicts the fixed rational relation, proving Theorem 1.

This proof uses only the fixed-form version of the theorem, not a moving-target extension of it. In particular no claim of a bound on the rank of the multiplicative group generated by the moving coefficients is necessary. A zero real sum causes no problem: it already lies in a proper subspace and the same valuation argument excludes it. The number of dimensions may drop when c_j=0; fixing the support accounts for this explicitly. The non-effective threshold is the only reliance on the non-effective portion of the cited theorem.

## 4. A polynomial-in-a lower bound (Theorem 2), including the fixed-X branch

We now return to ACTUAL finite prime forests. An earlier result bounds e in terms of X. For completeness, a slightly looser elementary estimate suffices here:

    e < 5^X (X + floor(log_5(2Y+3))) <= 3 X 5^X.     (4)

Here is a direct proof. Sort D5 increasingly, and at any prefix write its product f=2^H5^W/R, where H,W are its h,t totals and R is the ordinary boundary-root product. The prefix is downward closed; cancellation of all internal ordinary factors gives this equality. Since H<=Y and T=2^(Y+1)/5^X, the positive gap T/f-1 is an integer multiple of 5^(-X-W), hence >=5^(-X-W). If p is the next vertex, all remaining vertices have label >=p, their number is <=Y, and p<=5^e since every odd root divides (5^e+1)/2 and children are smaller. Also T/f<2. From

    T/f=(1+5^-e) product_remaining (1+1/q),

we obtain T/f-1 <= 2 log(T/f) <= 2(Y+1)/p. Hence p+1 <= (2Y+3) 5^(X+W), and its t=v5(p+1) is at most X+W+c, with c=floor(log_5(2Y+3)). Each positive t therefore increases z0=X+W by at most the recurrence z0 -> 2 z0+c. There are at most Y such vertices. At the end z0=e, so e<=2^Y(X+c)-c<5^X(X+c). Finally Y<3X gives 2Y+3<6X+3<=5^(2X) for X>=1 (the last inequality follows at X=1 and by induction). Thus c<=2X. This is a re-derivation of a previously established type of fixed-X bound, not a newly counted result. It also states why the prime-forest input matters in this section.

Suppose now P has degree<=d, P(U,V)=0 and **P(u,V) is not identically zero as a polynomial in u**. This last condition is essential; a vertical relation depending only on V cannot constrain a when X,e are fixed. Write V=v/w in lowest terms. Its numerator and denominator are at most 5^e+1 by Section 1. Multiplying P(u,V) by w^d gives a nonzero integer polynomial in u, with U as a root. Its degree is at least one, and its leading coefficient has magnitude <=(d+1)H(P)(5^e+1)^d. The denominator of U in lowest terms is divisible by 2^(a-Y), since 2^a+1 is odd. The rational root theorem therefore gives

    a-Y <= log_2((d+1) H(P)) + d log_2(5^e+1).      (5)

For any fixed 0<kappa<1/(2d+1), choose kappa<delta<1/(2d+1). Theorem 1 with C=1 implies, for every actual solution and relation of this degree,

    X <= X0(d,1,delta) + delta^-1 log_5 H(P).

This follows directly for X>=X0 and is automatic for X<X0. Substituting in (4) and using Y<3X, (5) yields a uniform constant C_(d,delta) such that

    a <= C_(d,delta) H(P)^(1/delta) (1+log H(P)).

Since kappa<delta, the extra logarithm is absorbed by H(P)^(1/kappa-1/delta) for H(P)>=1. Therefore:

**For every fixed d>=1 and 0<kappa<1/(2d+1), there is c_(d,kappa)>0 such that EVERY actual H2 solution and every nonzero integer polynomial P of total degree<=d satisfying P(U,V)=0 and P(u,V) not identically zero obey H(P)>=c_(d,kappa) a^kappa.**

This covers both X bounded and X unbounded, all forest shapes, and arbitrary ray errors. In particular, a family on which a relation of uniformly bounded degree and uniformly bounded coefficient height genuinely constrains U has bounded a and e. More generally, if H(P)<=C 5^(delta X) with delta<1/(2d+1) and the same nonvertical requirement, Theorem 1 first bounds X, (4) bounds e, and (5) bounds a. There is no numerical effective value of c or X0 claimed here. Theorem 2 concerns a lower bound for relation height, NOT an upper bound on a absent a height cap.

## 5. Why this does not yet establish the original H2

The two normalized source ratios are rational, so relations always exist if arbitrarily large coefficients are allowed. The finite seed/polynomial-dependence families from the preceding report provide particular algebraic curves; Theorem 1 now deals with all bounded-degree curves with slowly growing coefficients, independent of their derivation. But we have not shown that an arbitrary complete prime forest forces any relation with coefficients below the new bound, or that such a relation is nonvertical. Theorem 1 actually holds for relaxed transfer triples without prime forests, where a,e,X are not bounded. A larger lower bound on the coefficient height is not itself an exclusion of all those triples. The fixed-X multiple-ray and arbitrary changing forest cases remain open. No new unconditional branch closure, no completion percentage increase, no new Lean-accepted H2 declarations.

## 6. External theorem, arithmetic controls and status

- J.-H. Evertse, *The p-adic Subspace Theorem*, May 2011, Theorem 1.1 (Schlickewei 1977): https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf . First page inspected visually. We use r=n (exactly m independent forms in m variables at each place), primitive integer vectors, fixed rational forms; the product and height estimates above verify its hypotheses. No use of a moving-coefficient theorem or an unverified quantitative constant.
- The original problem remains listed open at https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 (public problem records retrieved; no new remote repository operation).
- `audit.py` standard library: 900 polynomial controls, 360 planted nonvertical relations, 360 recognized vertical relations, 1,726 removed hyperbola factors in the counted primary groups, 6,433 weighted coordinates, 1,500 exact unique-minimum-valuation controls; three known small actual balances and five five-source prefixes. Some auxiliary vertical-polynomial evaluations are not counted in the primary factor/coordinate totals. These tests include relaxed integer transfer triples and deliberately constructed relations of large height; they are NOT actual H2 solutions.
- `verify.py` independent SymPy exact multivariate division instead of the diagonal procedure; 480 polynomial divisions, 364 removed factors, 2,282 weighted coordinates, 120 rational-root checks, 120 vertical relations. Finite linear-height regression: 144 modular congruence rows for 1<=X<=16 and nine exponent-offset pairs, independently brute-forced 54 rows with X<=6. Three rows (all X=1) had nonzero relations of height<=floor(5^(X/4)); all other 141 rows had none. This is solely a finite control and not a proof of an asymptotic threshold. Independent small five-source factorization found the valid e=1,2,4 controls in 1<=e<=15 under the tested squarefree closure and transfer conditions, six prefixes. No high-e genuine H2 solution appears in the tests.
- `MovingCurveArithmetic.lean` is an elementary arithmetic candidate, not a formalization of Theorems 1–2. Lean/lake not available in this runtime. No compilation or axiom audit, new kernel acceptance zero. External theorem is a paper input, not a Lean axiom added to an official submission.
- `RUN.sh` reruns both scripts, compares the outputs and verifies all SHA256SUMS. SymPy 1.14.0 was used for the independent implementation. No finite control substitutes for the general proof. Pending local ledger/index entries provided. No remote write or official submission, assignment, lease, beat, note or status change.
