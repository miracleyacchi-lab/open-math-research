# Polynomial signatures at 1 and -1, and the exact cyclotomic part

2026-12-07 JST. Baseline: `348fdcd461456f04e40f2b330acefa65075764ce`. Investigator `/root/prime_rigidity`. Existing completed manuscripts were not edited.

## 1. Outcome and retained hypotheses

The all-branches root-disk and prime-core theorem gives an exact classification of the cyclotomic factors of every actual tree polynomial. It also gives nonvanishing at -1 except for the vertex 3 and a nonzero fixed-representation resultant against the binary source polynomial. These conclusions do not bound the degree.

The conjectural shortcut k_p<=1 is false even for a pure, complete, distinct-prime, unique-supply tree. The root 19051 gives exact multiplicity two. A second tree with total five-charge two gives the same multiplicity. A third genuine tree shows that multiplicity in the bivariate polynomial can increase after specializing U=5; the two multiplicities must be distinguished.

No uniform bound for k_p, the number of vertices, either source exponent, or H2 has been proved. In particular, no bound k_p<=2 is asserted from the examples. The exact remaining cancellation in the derivative at 1 is recorded below.

An ordinary prime means a prime outside {2,5}. We retain the complete actual rows

    p+1=2^h_p 5^w_p product_(q child of p) q,
    h_p>=1, w_p>=0,

with distinct prime labels, ordinary multiplicity one and global unique supply. These are consequences of the ordinary valuations of exact balance (E), and the local statements below need only these genuine forest properties. Define

    P_p(Z,U)=U^w_p Z^h_p product_q P_q(Z,U)-1,
    F_p(Z)=P_p(Z,5),
    H_p=sum_(subtree) h, W_p=sum_(subtree) w.

Thus F_p(0)=-1, F_p(2)=p, degree F_p=H_p and leading coefficient 5^W_p. The previously proved all-branches theorem says that all roots have modulus less than rho, where rho^3-rho^2-1=0 and rho<3/2. If

    k_p=ord_(Z=1) F_p,
    G_p=F_p/(Z-1)^k_p,

then G_p is primitive and irreducible over Q. Distinct actual vertices have relatively prime G_p. These statements are inputs, not new discoveries of this note.

## 2. Exact value and derivative recurrences at 1

Put s_p=F_p(1), t_p=F_p'(1), and u_p=F_p''(1). Direct differentiation, without dividing by any possibly zero child value, gives

    s_p=5^w_p product_q s_q-1,
    t_p=5^w_p [h_p product_q s_q
               +sum_q t_q product_(r!=q) s_r].

Consequently

    k_p>0
    iff w_p=0, all child values s_q are +1 or -1,
        and product_q s_q=1.                         (1)

The empty child product is one, so (1) includes pure leaves. A charged vertex itself has k_p=0. A child with positive k_q forces s_p=-1, so adjacent vertices cannot both have a zero at 1.

When (1) holds, every denominator in the following formulas is a nonzero integer unit:

    F_p'(1)=h_p+sum_q t_q/s_q.                        (2)

If this first derivative is also zero, then

    F_p''(1)=-h_p+sum_q [u_q/s_q-(t_q/s_q)^2].         (3)

Indeed apply the logarithmic derivative to M(Z)=Z^h_p product_q F_q(Z), for which M(1)=1 and F_p=M-1. Formula (3) is the second logarithmic derivative when the first is zero.

There is no valid sign argument in (3) merely from primality or the root disk. Genuine tree polynomials with unit value at 1 can have positive as well as negative second logarithmic derivative there. For a positive-sign control, the parent's existing probe gives the complete rows 3+1=4, 7+1=8, 11+1=4*3, 1231+1=16*7*11. All labels are prime with unique supply, and

    F_1231=Z^4(Z^3-1)(Z^4-Z^2-1)-1,
    (F_1231(1), F_1231'(1), F_1231''(1))=(-1,-3,-18),
    F_1231''(1)/F_1231(1)-(F_1231'(1)/F_1231(1))^2=9>0.

In the same tree F_11=Z^4-Z^2-1 has the corresponding value -14. Neither strict concavity at 1 nor nonvanishing of (2) has been assumed.

### A count of zero-valued vertices, rather than their multiplicities

Let Z(T) count vertices v in a nonempty tree T with F_v(1)=0, and let L(T) be its actual leaf count. Then

    Z(T)<=2L(T)-1,
    Z(T)<=2L(T)-2 if F_root(1)>0.                    (4)

This elementary bound holds for the stated positive integer recursion even without primality. At a leaf, s=5^w-1 is either zero or positive, and the two claims hold. At a vertex with at least two children, summing the first child bounds and adding at most one new zero gives 2L-d+1<=2L-1; if the root is positive, it contributes no zero and gives 2L-d<=2L-2. At a unary positive root, its child value must be positive, so the stronger child bound applies. A unary zero root has w=0 and child value one, again permitting the stronger child bound followed by one new zero. A unary negative root adds no zero.

For a forest with r nonempty root components, (4) gives Z(F)<=2L(F)-r. It does not bound the sum of the multiplicities k_v, and it yields no absolute size bound when the leaf count is uncontrolled. It is included as a structural count, not as a conditional replacement for H2.

## 3. A general exact double-zero construction

Let m,r,s,t,u be positive integers and w>=0. Define the formal polynomials

    A(Z)=5^w Z^t (Z^r-1)(Z^s-1)-1,
    B(Z)=Z^u(Z^m-1)-1,
    F(Z)=Z^m A(Z)B(Z)-1.

Their first two jets at 1 are

    A(1)=-1, A'(1)=0, A''(1)=2*5^w*r*s,
    B(1)=-1, B'(1)=m, B''(1)=m(2u+m-1).

Substitution gives

    F(1)=F'(1)=0,
    F''(1)=-2[5^w*r*s+m(m+u)]<0.                    (5)

Thus the multiplicity is exactly two, for every choice of these positive parameters. This is initially a formal construction. To obtain a genuine local forest one must additionally verify that its evaluated labels are distinct ordinary primes, that all displayed rows are complete, and that the three leaf subtrees do not overlap. The following two cases satisfy every one of those requirements.

### 3.1 Pure witness: root 19051

The parent investigator independently found this case in its finite signature probe. Take (r,s,m,t,u,w)=(3,5,2,1,2,0). The complete rows are

    3+1=2^2,
    7+1=2^3,
    31+1=2^5,
    11+1=2^2*3,
    433+1=2*7*31,
    19051+1=2^2*11*433.

All six labels are distinct primes. Here W=0, H=15, F''(1)=-46 and k_19051=2. The ordinary abundance is 2^15/19051<2. Its value at -1 is four. This disproves k<=1 under the genuine local forest hypotheses, including the pure case. It is not asserted to be an entire source forest of an exact-E solution.

### 3.2 Charged witness: root 4089307

Take (r,s,m,t,u,w)=(3,7,2,1,3,2). The complete rows are

    3+1=2^2,
    7+1=2^3,
    127+1=2^7,
    23+1=2^3*3,
    44449+1=2*5^2*7*127,
    4089307+1=2^2*23*44449.

All six labels are distinct primes. Here W=2, H=18, F''(1)=-1070 and k_4089307=2. The ordinary abundance is 25*2^18/4089307<2, and F(-1)=100. The root itself has w=0, in agreement with (1); positive charge lies in a descendant.

These are counterexamples to a proposed local multiplicity-one inference, not counterexamples to H2. No simultaneous completion of the two original sources is claimed.

## 4. Bivariate and specialized multiplicities are different

Define

    kappa_p=max{k:(Z-1)^k divides P_p(Z,U) in Z[Z,U]}.

Always kappa_p<=k_p, but equality need not hold, even with total five-charge one. Consider the complete genuine chain

    79+1=2^4*5,
    157+1=2*79,
    313+1=2*157,
    2503+1=2^3*313,
    20023+1=2^3*2503.

All five labels are prime. Its bivariate polynomial is exactly

    P_20023(Z,U)=U Z^12-Z^8-Z^7-Z^6-Z^3-1.

Hence P_20023(1,U)=U-5, so kappa_20023=0. On the other hand

    F_20023(1)=0, F_20023'(1)=36,

so k_20023=1. At Z=2 the other specialization is 4096U-457, whose value at U=5 is 20023. This example has complete rows and unique supply; it is not merely a free-polynomial countermodel.

In general write the exact shifted expansion

    P_p(1+T,U)=sum_j J_(p,j)(U) T^j.

Then kappa_p is the first index with J_(p,j) not identically zero, whereas k_p is the first index with J_(p,j)(5) nonzero. If specialization increases the multiplicity, U-5 divides the first nonzero J_(p,kappa_p). Thus a bivariate factorization result removing (Z-1)^kappa_p must not remove the specialized exponent k_p instead. The displayed chain shows that this distinction is necessary at W=1 already.

## 5. Complete classification of nontrivial cyclotomic factors

Let Phi_n denote the n-th cyclotomic polynomial, and take n>1. For every genuine tree,

    Phi_n divides F_p
    iff p is a pure Mersenne leaf 2^h-1,
        h is prime, and n=h.                       (6)

Proof: Phi_n is relatively prime to Z-1. If it divides F_p, it divides the primitive irreducible core G_p and therefore equals G_p under positive-leading normalization. In particular G_p is monic. Its leading coefficient is 5^W_p, forcing W_p=0, so the entire tree is pure. A pure internal tree has a positive real root greater than one: pure leaves have root one, and a child's largest positive root makes its parent equal to -1, while the parent tends to positive infinity. That real root persists in G_p after removing Z-1, contradicting cyclotomicity. The tree is therefore a pure leaf. Primality of 2^h-1 forces h prime, and Z^h-1=(Z-1)Phi_h. The converse is immediate.

This immediately gives

    F_p(-1)=0 iff p=3.                              (7)

At p=3 the root -1 has multiplicity one. The proof does not add a separate vertex 3 to an arbitrary forest, which could violate supply; it uses the single-tree classification directly.

More generally, for every integer N>=1, with monic gcd in Q[Z],

    gcd(F_p(Z),Z^N+1)
      = Z+1 if p=3 and N is odd,
      = 1 otherwise.                               (8)

Indeed Z-1 never divides Z^N+1. For odd prime h, a primitive h-th root of unity cannot have a power equal to -1, while Phi_2=Z+1 divides exactly for odd N. Statement (8) holds for every genuine vertex, whether or not it is a source root.

## 6. Connection to the actual source equation

In the binary source, a pure Mersenne leaf root other than 3 is impossible: the prime 2^h-1 has ord_p(2)=h, an odd prime, and so cannot divide 2^a+1. The exception 3 is a source root exactly when a is odd. Thus for the actual binary root product polynomial A_2(Z)=product_(binary roots p) F_p(Z),

    gcd(A_2(Z),Z^a+1)
      = Z+1 if a is odd,
      = 1 if a is even.                             (9)

Equivalently A_2(-1)=0 exactly for odd a, with multiplicity one at -1. The five-source product at -1 vanishes exactly for odd e, again from the source allocation of the prime 3. These are polynomial signatures of the actual prime allocation; they do not identify either source product polynomial with a monomial source polynomial.

For every binary source root p!=3,

    R_(p,a)=Res_Z(G_p(Z),Z^a+1)

is a nonzero integer divisible by p. Nonvanishing follows from (8), and divisibility follows because the reductions of both polynomials modulo p have the common root 2. No common cyclotomic factor has been silently discarded. This supplies the nonvanishing input for the companion `POLYNOMIAL_ARITHMETIC.md` investigation.

The immediate fixed-representation size estimate still retains the unknown degree d_p=deg G_p:

    0<|R_(p,a)|
      <=5^(a W_p) (1+rho^a)^d_p.                  (10)

Here the root formula for the resultant uses leading coefficient 5^W_p and all d_p roots of G_p. Multiplication over distinct source roots permits division by their product, but does not remove the W and d terms on the right. Thus nonvanishing at this fixed representation does not yield an upper bound on a. Existing compressed-resultant methods also retain their degree and residual-charge costs. No unproved uniform version of those methods is invoked.

## 7. What the uniform derivative excess implies for k

The companion proof `SOURCE_LIFT.md`, Sections 2–4, establishes for every genuine forest, in particular a single subtree,

    0<=epsilon_F(2)<197/24,
    epsilon_F(z)=z F'(z)/F(z)-deg F.

For F=(Z-1)^k G with d=deg G, factorization gives exactly

    epsilon_F(2)=k+epsilon_G(2),
    epsilon_G(2)=sum_(alpha root G) alpha/(2-alpha).

For |alpha|<rho<2, the real part of alpha/(2-alpha) exceeds -rho/(2+rho). Summing conjugate pairs therefore proves

    k<197/24+[rho/(2+rho)]d,

or, using H=k+d,

    k<197(2+rho)/(48(1+rho))
       +[rho/(2(1+rho))]H.                         (11)

The coefficient of H is approximately 0.297. This is a degree-dependent restriction, not an absolute multiplicity bound. Primality and integer coefficients rewrite the core excess as

    epsilon_G(2)=[2G'(2)-d p]/p,

whose integrality spacing can be as small as 1/p. No degree-independent lower bound epsilon_G>=-C was obtained. For a Mersenne leaf, G=Phi_h and epsilon_G=h/(2^h-1)-1 approaches -1. The tempting extrapolation epsilon_G>=-1 is false even for a genuine pure tree containing no vertex 3, as the following fixed witness proves.

### 7.1 A genuine 3-free counterexample to epsilon_G>=-1

The parent investigator supplied the complete rows

    7+1=2^3,
    31+1=2^5,
    127+1=2^7,
    223+1=2^5*7,
    7873+1=2*31*127,
    14045431+1=2^3*223*7873.

Every label is prime, all rows are complete, and ordinary supply is unique. This is the general construction (5) with (r,s,m,t,u,w)=(5,7,3,1,5,0):

    A=Z(Z^5-1)(Z^7-1)-1,
    B=Z^5(Z^3-1)-1,
    F=Z^3AB-1.

It has H=24, W=0, k=kappa=2, and F''(1)=-118. Exact differentiation at 2 gives

    epsilon_F(2)=9613488/14045431,
    epsilon_G(2)=-18477374/14045431<-1.

Its abundance 2^24/14045431 is less than two. Consequently neither removal of charged vertices nor exclusion of the prime 3 restores that proposed lower bound. The witness is a genuine local tree; it is not asserted to complete the original two sources or H2. It rules out the particular constant one, not all possible uniform constants C.

## 8. Verification, comparison with prior work, and exact remaining gap

The standard-library script `verify_signatures.py` verifies the five fixed local trees. It proves all 19 distinct listed labels prime by trial division through their integer square roots, checks every complete row and unique supplier, constructs the bivariate recursion, and computes the shifted jets and both multiplicities exactly. The output is `verify_signatures.json`. For the roots 19051,4089307,20023,14045431,1231, the specialized multiplicities are 2,2,1,2,0, while their bivariate multiplicities are 2,2,0,2,0. The pure 19051 witness and the log-second-sign control 1231 were supplied by the parent's independent finite probe; the all-size derivative explanation for the double roots is (5). The 3-free 14045431 witness was supplied by a separate direct application of the same template. No finite computation is used as evidence for a universal k bound or the existence of an H2 solution.

Prior sources read and compared include:

- `Reports/all-branches-prime-polynomials-20261207/PROOF.md` and its reviewed consequences, used as the root-disk/irreducibility input.
- `Reports/prime-source-continuation-20261207/continuation_global_arithmetic.md`, especially the highest-coefficient identity and pure-tree positive-root argument.
- `Reports/reverse-charge-coefficient-20261206/PROOF.md`, whose reverse-antichain expansion and coefficient tails do not classify the present root-at-one multiplicities.
- `Reports/unit-signature-20261206/PROOF.md`, which treats bounded-edit S-unit signatures rather than F_p(1).
- `Reports/terminal-polynomial-20261203/README.md` and `Research/2026-12-03/rootward-modular-cut/README.md`; their fixed-topology recovery and cut-unit rigidity do not make the present value-at-one recurrence finite-state uniformly.
- The prior fixed-representation root-disk/resultant reports compared in the preceding continuation, and the current companion `SOURCE_LIFT.md` for (11).

Targeted searches for evaluations at +/-1, root multiplicities and cyclotomic factors were also made. They are not an exhaustive archival or worldwide priority audit. The ordinary fact that a Mersenne prime other than 3 cannot divide 2^a+1 is inherited elementary source arithmetic, not a new numerical exclusion.

The new classification (6)–(8), the exact value/jet restrictions, and the distinction between kappa and k retain genuine arithmetic. They leave noncyclotomic irreducible cores of unbounded possible degree. The count (4) retains the uncontrolled leaf count, and (11) retains the uncontrolled degree. None supplies the common uniform exponent bound required by H2. No new Lean run, formal acceptance, GitHub mutation, or completed source/H2 witness is claimed.
