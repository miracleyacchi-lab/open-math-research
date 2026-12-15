# Effective source-local exponent bounds via protected smooth-denominator peeling (2026-12-15 JST)

Status: mathematical proof using the explicit rational-field form of Matveev's theorem; exact arithmetic regression. No Lean/kernel/official submission, no unconditional bound on critical counts, no H2 or #1052 closure. The new contribution is an EFFECTIVE, explicit bound on the odd-source exponent from its compressed critical count, and consequently an explicit two-source a cap under bounded critical counts, with no restriction on the dyadic layer. Earlier source-local-sunit-fermat and local-charge-dominant-antichain use ESS (ineffective for their height constants); the compressed forest, protected-prefix and signed-binary-transition ingredients here are credited to the prior reports. No exhaustive novelty claim.

## 1. Actual exact single-five setting

Let n=2^a 5^e prod_{p in P}p be an actual unitary perfect number, a,e>=1, ordinary distinct odd primes P outside {2,5}. Thus

    (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.

Unique ordinary supply of multiplicity one and decreasing child labels give two disjoint complete ordinary forests. Each ordinary row p+1=U_p prod_children q has U_p=2^h_p 5^w_p, h_p>=1,w_p>=0. For a complete forest T let F(T)=prod(1+1/p)<2; its root product R satisfies R F(T)=D=prod_{p in T} U_p. Define M(T) to count leaves, branching vertices, and unary vertices with U_p!=2, each only once. Thus for the official total L leaves and K internal vertices of multiplier !=2, M2+M5<=2L+K, since branching vertices number at most L (indeed <= L minus root count). For the two colors put M2,M5 and N_i=3^M_i. The valuation identities are X=v5(2^a+1)+sum_binary w<=e, Y=sum_five h=floor(X log_2 5). No fixed-e or fixed-transfer assumption is used.

## 2. Smooth-denominator expansion: preserved under unary compression

Compress pure multiplier-two unary stretches. Above an essential node with multiplier U and ell successive pure unary ancestors, its expression is

    p_top=1-2^(ell+1)+2^ell U prod_child expressions.

The leading smooth product is D_top=2^ell U prod_child D_child. By induction, every indexed signed term of this expanded expression is plus/minus a positive integer S-unit (S={2,5}) DIVIDING D_top: both 1 and 2^(ell+1) divide D_top (U even), and every term in the last product divides it componentwise in valuations. This property is preserved in a product of disjoint trees and when multiplied by a positive S-smooth integer. The indexed leading term D_top appears. A compressed tree with M essential vertices has at most 3^M indexed terms: for child counts m_i, 2+prod_i 3^m_i<=3^(1+sum m_i). The forest product obeys the same bound, with empty forest product 1.

In particular after normalizing by its full smooth product, a complete forest is represented by a bounded number of signed reciprocal smooth integers,

    R/D = sum_(i=1..n) eps_i/d_i,

where d_i are positive 2,5-smooth integers dividing D, eps_i=+/-1, n<=3^M, at least one d_i=1. We may reorder the terms by increasing d_i; signs and possible coincidences are retained. This denominator-divisibility property is the ingredient allowing explicit height peeling, unlike a general multivariable S-unit equation.

## 3. General protected peeling lemma (effective, no ESS)

Let beta in {2,5}, E>=1, G>=1 an integer (not necessarily smooth), A0 a positive 2,5-smooth integer and A=G A0. Suppose

    beta^E+1=A sum_(i=1..n) eps_i/d_i,
    n<=N, d_1=1<=...<=d_n, d_i|A0,
    beta^E+1<=A<3 beta^E.                         (1)

Suppose in addition EVERY integer A eps_i/d_i is divisible by a common g>1 coprime to beta. (For the odd source, g=2,G=1; for the binary quotient with known base factor, take g=G=2^b+1.) Thus no prefix A P_k, P_k=sum_(i<=k)eps_i/d_i, can equal beta^E. Signs may repeat and P_k need not be positive.

Write B=4E+4, L=1+ln B, C=10^12, V=1+ln G+ln N and Z=V+ln(6N)+1 (all logs natural). For P_k>0 set Lambda_k=A P_k/beta^E-1, which is nonzero by protection. If P_k is written in lowest terms, its denominator divides lcm(d_1,...,d_k). Each d_i is 2,5-smooth and <=d_k, so the logarithm of this lcm is at most 2 ln d_k. Since |P_k|<=N, the rational logarithmic height of G P_k is at most ln G+ln N+2 ln d_k. Also A0<3 beta^E, so the exponents in A0/beta^E have absolute values <= B.

Use the degree-one rational case of Matveev's explicit bound, with at most three positive rational bases 2,5,G P_k (zero exponents and trivial bases may be omitted). Their height parameters can be 1,2,V+2 ln d_k. The multiplicative constant is dominated by C since 1.4*30^6*3^4.5*2<10^12. With only one nontrivial base the elementary rational denominator bound suffices as well. We have

    |Lambda_k| > exp(-C L(V+2 ln d_k)).             (2)

The full sum gives, for k<n,

    |Lambda_k| <= beta^(-E)+3N/d_(k+1),             (3)

and for k=n the absolute value is exactly beta^(-E).

If E ln beta <= C L(V+2 ln d_k)+ln 2, stop. Otherwise (2)-(3) give

    ln d_(k+1)< ln(6N)+C L(V+2 ln d_k).             (4)

If P_k<=0, the remaining terms have sum >= (beta^E+1)/A>1/3; hence d_(k+1)<3N, and (4) still works. At k=n the full prefix is positive and (2) forces stopping. This handles all signs and zero partial sums, without assuming nondegenerate many-term S-unit equations.

Set z_k=Z+2 ln d_k. Then z_1=Z and, whenever not yet stopped, z_(k+1)<=5 C L z_k since CL>=1 and Z>=ln(6N). At the stopping index E ln beta<=2 C L z_k. There are at most N terms, hence

    E ln beta < Z (5 C L)^N.                       (5)

This already gives an explicit implicit inequality. Since L<4+ln E and ln beta>1/2, put t=ln E>=0 to get

    t < ln(2Z)+N ln(5C)+N ln(4+t).

Using 4+t<=4N exp(t/(4N)) (N>=1) yields the fully explicit bound

    E < [2Z (20 C N)^N]^(4/3).                     (6)

Here Z=2+ln G+2 ln N+ln 6 <4+ln G+2 ln N. Every step uses only the explicit three-base Matveev inequality and elementary rational arithmetic, NOT the ineffective height constants of ESS. If desired replace the exponent 4/3 by 2 and bound ln N<=N to obtain integer arithmetic bounds.

Without the protection, the argument still runs until a prefix first equals beta^E, but cannot assume this case away. For an unprotected full binary source take G=1: at such a prefix A P_k=2^a, at least one of its denominators must have v5(d_i)>=v5(A)=X, or else every term is divisible by 5. Thus X<=ln d_k/ln5<=Z(5CL)^(N-1)/(2 ln5). If no such prefix occurs, (6) bounds a. This optional explicit log-a-dependent bound is weaker than the previously proved ineffective uniform X(M2), but clarifies why the protection matters; it does not settle the unbounded-dyadic case from M2 alone.

## 4. Fully explicit odd-source exponent bound

For the full five-source forest, 5^e+1=2 R5 exactly, because v2(5^e+1)=1 and no factor 5. Normalize its compressed expression by A=2D5, so G=1, A0=A, g=2. By complete-forest telescoping, A=(5^e+1)F(Five), hence A<2(5^e+1)<3*5^e. Apply (6) with beta=5, E=e, N=N5=3^M5. In particular the following convenient positive integer upper bound is valid:

    e < E5(N5) = [(8+4N5) (20*10^12*N5)^N5]^2.    (7)

This is a completely effective source-local bound independent of M2,a,X, actual transfers and unary lengths. It applies for every e parity and dyadic valuation, including the sibling 8|e. The dependence on M5 is enormous but explicit.

Packet-local variant: if 5^(m u)+1 with u odd has quotient (5^(mu)+1)/(5^m+1), compress only the complete ordinary forest of that quotient, with n<=N. Multiplying by G=5^m+1 restores (1); all terms are divisible by even G, and A<3*5^(mu). Equation (6) bounds mu with Z<4+ln(5^m+1)+2ln N. In particular when e=bq, b in {1,2,4}, q prime, this gives an explicit absolute bound on q as a function of the critical count of ONLY the single nonbase packet, independent of the base forest and binary forest. No critical-count bound shown. The bound is not uniform in m if m varies.

Binary fixed dyadic layer: for a=b u, b=2^v2(a), take G=2^b+1 (fixed if b is fixed), compress the complete ordinary forest of the nonbase quotient including its direct smooth factors. All terms divisible by G, coprime to beta=2. Condition (1) holds; (6) gives explicit a bound in terms of fixed b and only the quotient complexity, without factoring the base. For a prime Fermat base 2^b+1 with b>=4, its p+1 row gives (p+1)/2=2^(b-1)+1=3*5^w*prod_otherchildren. Compress only those child trees, take G=3, g=3, beta=2, E=b-1. Thus (6) also bounds b explicitly in this prime-base subcase. An arbitrary composite Fermat base is not covered by this latter argument alone.

## 5. Effective a bound when both source critical counts are bounded, all dyadic strata

Use (7) to obtain X<=e<E5, then use elementary known binary arguments (reproved briefly).

### 5.1 Odd part of a

Put t=v2(a), b=2^t, u=a/b odd. Q=(2^(bu)+1)/(2^b+1) is the product of its smooth 5 factor and disjoint ordinary root trees, with compressed expression at most N2 terms +/- 2^k 5^w, w<=X<=e. Each 5^w has a binary expansion with <=3e+1 one digits (since log_2 5<3). Thus Q is a sum of at most N2(3e+1) signed powers of two. The number of transitions between zero and one in the binary expansion padded with zeros at both ends changes by at most two under adding or subtracting a power of two, when the result is nonnegative: the carried/borrowed run flips and only the two outer boundaries may change. Order positive terms before negative terms so all intermediate values are nonnegative. So Q has at most 2N2(3e+1) transitions.

But

    Q=1+sum_{j=1..(u-1)/2}(2^(2bj)-2^((2j-1)b)),

so its binary expansion consists of disjoint intervals of ones, each of length b, plus bit 0 (when b=1, the first interval meets bit 0). It has at least u-1 transitions. Therefore

    u <= 1+2N2(3e+1).                              (8)

### 5.2 Dyadic valuation of a, without any Fermat factorization

For t>=2, Fermat base 2^(2^t)+1 divides 2^a+1, is 5-free, and is 2 mod3, so some ordinary root p=2 mod3 supplies the unique ordinary prime 3 (with valuation one). Its descendant 3 is a leaf. The order of 2 modulo p is 2^(t+1), so p=1 mod2^(t+1) and v2(p+1)=1. Let D0=(p+1)/2; then D0=1 mod2^t. Factor the child 3 OFF before expanding the other children and the row's 5 factor. We get

    D0=sum_{i=1..s} c_i 2^k_i,
    s<=N2, k_i>=0, 3|c_i, |c_i|<=3*5^e.

All exponents of 5 in the compressed terms are <=X, so the coefficient bound holds. Sort k_i ascending. Put H=ceil(log_2(1+3N2 5^e)). Every protected prefix P_j=-1+sum_{i<=j}c_i2^k_i is nonzero (-1 mod3). For j<s, since full D0-1 divisible by 2^t and the suffix is divisible by 2^k_(j+1), P_j is divisible by 2^min(t,k_(j+1)). In particular k_1=0 for t>0. For j>=1,

    |P_j| <= (1+3N2 5^e)2^k_j <= 2^(H+k_j).

Hence min(t,k_(j+1))<=H+k_j. If some k_i>=t this inductively implies t<=(i-1)H; if all k_i<t, apply the same magnitude bound to full nonzero D0-1 to get t<=s H. Thus in all cases t<=N2 H. For t=0,1 the same inequality is automatic. No assumption about actual Fermat factorization.

Using e<E5 and 5^e<2^(3E5), choose

    H0 = 3 E5 + ceil(log_2(1+3N2)).

Combining with (8), the explicit all-layer bound is

    a <= 2^(N2 H0) [1+2N2(3 E5+1)].               (9)

This holds for all actual single-five balances with bounded M2 and M5, hence in particular if official R2 bounds on L,K are supplied (take both N_i<=3^(2L+K)). It is an absolute numerical bound for every specified complexity pair, NOT independent of those parameters. No proof that M2 or M5 is uniformly bounded. Thus official H2 and R2 children remain open. In particular we do not claim that this replaces the already merged logic of R2, only that the source-exponent step is made effective without an ESS height constant.

## 6. Sources, tests, and remaining limits

- Matveev explicit bound: https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf Theorem 3; primary E. M. Matveev, Izv. Math. 64 (2000), DOI 10.1070/IM2000v064n06ABEH000314.
- Official exact assigned H2 (read 2026-12-15): https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; original https://www.erdosproblems.com/1052.
- Prior internal reports: source-local-sunit-fermat-20261214, local-charge-dominant-antichain-20261215, signed-binary-runs-20261208, low-root-charge-packets-20261215, five-frontier-valuation-20261215. Prior protected prefix and binary transitions are expressly credited. Prior ESS-based arguments prove existence of source-local bounds; here explicit Matveev peeling is based on integer divisibility of compressed terms and prefix protection. Targeted review, no comprehensive priority audit.

The proof of finite exponent bound is all-size, not computational. Regressions check compression, term divisibility, prefix height/protection, integer constant comparisons, binary transitions, and protected 2-adic prefix estimates. No actual new unitary perfect number or official closure asserted. No numerical evaluation of astronomically large all-parameter bounds is needed for the proof.
