# Parity-carry obstruction and divisor-chain transfer budget

2026-12-15 JST. All-size paper theorems for actual unitary-perfect forests, including arbitrary moving odd repeated primes, arbitrary exponent size, and arbitrary tree depth, branching and foreign multipliers. No upper cutoff on an exponent is imposed. Not a solution of Erdős 1052, the assigned H2 or either R2 hypothesis. No Lean/kernel verification or official submission is claimed.

## 1. Actual sources and notation

For a unitary perfect integer, prod_{p^f||n}(p^f+1)=2n. It is even by the valuation argument. Hubs are 2 and the odd prime bases of exponent >=2. Every other ordinary odd prime has unique supplying factor of multiplicity one, and ordinary edges point to smaller prime labels. Thus any factor of a source numerator has a complete ordinary forest; the forests of disjoint multiplicative factors of a source are pairwise vertex-disjoint. This is unique supply, not merely disjoint root sets.

Fix an odd hub beta with exponent E, and a factor Q of beta^E+1. Write

    Q = D prod_{r root} p_r,
    p_v+1 = m_v beta^w_v prod_{q child} p_q.

Here D is the direct foreign-hub part of Q, m_v is its row foreign multiplier (always even since beta is odd), and w_v>=0 is own beta charge. Define M=D prod_v m_v, C=log2 M, L=number of ordinary leaves, W=sum_v w_v. Exact ordinary cancellation yields Q F = M beta^W with F=prod_v(1+1/p_v). Empty forests are allowed, with M=D=Q and L=0.

In the single-five problem put a=v2(n), e=v5(n), X=total five-charge from the binary source including its direct 5-factor, and Y=total dyadic height of the full five-source ordinary forest. Thus M_5=2^(Y+1), 2^Y<5^X<2^(Y+1), Y=floor(log2 5^X), and a>=Y. Denote the leaf count of that forest by L5<=Y.

## 2. Polynomial norm and parity-carry lemma

For the odd source use the own-charge indeterminate z:

    P_v(z) = m_v z^w_v prod_child P_q(z)-1,
    P_Q(z) = D prod_root P_r(z).

These are integer polynomials with P_Q(beta)=Q. Since every m_v is even,

    P_Q(z) == D (mod 2) coefficientwise.                    (1)

For a polynomial A write ||A||_1 for the sum of absolute coefficients. If T is a nonempty tree, with L_T leaves and M_T the product of its row foreign multipliers, then

    ||P_T||_1 + 1 <= 2^L_T M_T.                             (2)

Proof: for a leaf, m_v+2<=2m_v. For an internal vertex use ||P_v||_1<=m_v prod_child||P_q||_1+1. At least one child is present; the product of the inductive upper bounds has slack at least one over the product of child norms (the latter all >=1, because positive leading terms survive). Multiplying by m_v>=2 absorbs the +2. This proves (2). For a nonempty forest, multiplying root bounds gives

    ||P_Q||_1+D<=2^L M.                                    (3)

The extra slack D is from at least one nonempty root tree. For an empty forest ||P_Q||_1=M.

For any integer polynomial U with U(beta)=0, synthetic division by the monic polynomial z-beta gives R in Z[z] with U=(z-beta)R. Since ||zR||_1=||R||_1, reverse triangle gives

    (beta-1)||R||_1<=||U||_1.                              (4)

The norm of R is at least the number of its odd coefficients. We will determine exactly the parity of R without factoring any unknown prime. A polynomial equality only at beta is used; no identity of the forest polynomial with the cyclotomic polynomial is assumed.

## 3. Arbitrary odd quotient: uniform local degree cost

Let m,t positive integers with t>1 odd and mt odd-quotient dividing E, so Q=(beta^(mt)+1)/(beta^m+1) is an actual source factor. Q is odd (an alternating sum of an odd number of odd powers). Hence D odd and P_Q==1 mod 2. Use the exact polynomial difference

    U(z)=(1+z^m)P_Q(z)-(1+z^(mt)).

It vanishes at beta, so U=(z-beta)R. Reducing coefficientwise modulo 2, beta odd gives

    (z+1)R(z) == z^m+z^(mt) (mod 2),
    R(z) == z^m(1+z+...+z^(m(t-1)-1)) (mod 2).

This is an equality of polynomials in F2[z], with cancellation by the nonzero polynomial z+1. Thus R has EXACTLY N=m(t-1) odd coefficients. By (4),

    (beta-1)m(t-1) <= 2||P_Q||_1+2.

If the forest is nonempty, (3) and D>=1 absorb the +2. If empty, M=Q>beta^(m(t-1))/2, so 2M>=(beta-1)m(t-1) by Bernoulli's inequality. In both cases:

    (beta-1)m(t-1) <= 2^(L+1) M.                            (A)

This holds for EVERY actual odd-quotient factor without restriction on t,m, foreign primes, K,L or prime labels.

For the base factor Q=beta^b+1 (b a power of two in the application), D is even. Use U=P_Q-(1+z^b), which vanishes at beta; now R modulo 2 consists of all b monomials of degree 0,...,b-1. By (3),(4), D>=2 absorbs the +2, or in the empty case M=beta^b+1>=(beta-1)b. Hence

    (beta-1)b<=2^L M.                                      (B)

These are parity/carry theorems; no asymptotic prime-distribution or S-unit estimate is used.

### Single-five specialization

The base and quotient foreign products are 2^(H_b+1) and 2^H respectively, H the ordinary dyadic height, since v2(5^b+1)=1 and the quotient is odd. Therefore

    H_b+L_b >= log2(2b),
    H_Q+L_Q >= log2(2m(t-1)).                              (C)

The quotient statement includes all mixed-packet increments at once, not just prime powers or fixed complementary indices. Since t>=3, 2m(t-1)>mt; in particular each such increment has H_Q+L_Q>log2(mt). Integer ceilings may be taken; also H_Q>=ceil(log2(2m(t-1))/2) as L_Q<=H_Q.

## 4. Optimized full divisor-chain resource bound

Write E=b*u with b dyadic and u odd, and list the odd prime factors of u with multiplicities q_1>=q_2>=...>=q_k. Put E_0=b, E_j=b prod_{i<=j}q_i. The exact factorization

    beta^E+1=(beta^b+1) prod_{j=1}^k
                        [(beta^E_j+1)/(beta^E_(j-1)+1)]

partitions the source into disjoint complete forests, so M multiplicative and L additive. Apply (A),(B) and sum their logarithms:

    C_beta+L_beta >= log2((beta-1)b)
                  +sum_{j=1}^k log2((beta-1)E_(j-1)(q_j-1)/2).   (D)

This is valid for any ordering. Descending order maximizes the lower bound: the only order-dependent term is sum_j log2 E_j, which is maximized by decreasing logs, or directly by swapping adjacent factors. Define the optimized weighted chain statistic

    S(E) = (k+1)log2 b + sum_{i=1}^k (k-i+1)log2 q_i.

Since E_(j-1)(q_j-1)=E_j(1-1/q_j), (D) gives explicitly

    C_beta+L_beta >= S(E)+(k+1)log2(beta-1)-k log2 3.       (E)

Indeed each 1-1/q_j>=2/3. This is a general odd-hub transfer lower bound with no exceptional beta=3 parity or mixed-radical rank branch. By D>=2 and each row m_v>=2 for a full odd source, its L_beta<=number of rows<=C_beta-1. Thus

    2 C_beta >= S(E)+(k+1)log2(beta-1)-k log2 3+1.         (F)

The logarithmic lower bound can be made entirely integer-valued by taking ceilings on each local cost.

### Consequence for the assigned H2 (actually all single-five solutions)

For beta=5, E=e=b*u, C_5=Y+1, L_5<=Y. From (D),

    Y+L_5 >= log2(2b)+sum_j log2(2 E_(j-1)(q_j-1)).

Hence

    2Y >= S(e)+1+k log2(4/3).                              (G)

As the log q_i are sorted decreasing, their dot product with weights k,k-1,...,1 is >=(k+1)/2 times their sum. This follows by expanding sum_{i<j}(log q_i-log q_j)>=0. Therefore S(e)>=(k+1)/2 log2(be). In particular

    4Y >= (k+1)log2(be)+2+2k log2(4/3),
    a>=Y,
    X > S(e)/(2 log2 5), 
    (k+1) log2(be) < 4 X log2 5.                           (H)

A useful sharpened shape restriction: if temporarily X<=C0 log_5 e, then k+1<4 C0 (for e>1). This improves the factor-24 bound from weighted-packet-gap-20261214 in this comparable bounded-transfer/log-e regime. Neither X<=C0 log_5 e nor a uniform k or X bound is asserted. The prior multiplicative weight in the number of distinct exponent primes can be sharper in high radical rank; retain the maximum of the independent lower bounds.

Equivalently the new shape-sensitive upper bound is

    be <= 2^[(4Y-2-2k log2(4/3))/(k+1)] < 5^[4X/(k+1)].

This improves the earlier e<5^X when k>=4 (also gives the displayed extra strict factor at k=3). For every single-five solution, k(k+1) log2 3 < 4X log2 5. In the literal H2 one may replace log2 3 by log2 11, because the odd primes 3,5,7 are excluded from u: for odd e use e=1 mod6 and d=5,7; for v2(e)=1 use d=6,10,14; for v2(e)=2 use d=12,20,28. In the v2(e)=1 branch the same list additionally excludes q=11,13,17,19 via d=22,26,34,38, so log2 23 is valid there. (The odd-part prime multiset is empty if k=0.) These apply for every admissible e, not just a tested range.

## 5. Individual mixed packets: reciprocal parity

There is also a direct packet theorem that may be combined with divisor chains or used for disjoint mixed packets. For d>1 odd dividing u write R0=rad(d), m=b*d/R0, Q=Phi_(2R0)(beta^m), and N=m*phi(R0). The polynomial T(z)=Phi_(2R0)(z^m) is reciprocal, has even degree N, constant and leading coefficient 1, and T(1)=1 (the plus-power Mobius product gives 2^sum_mu=1). Thus T mod 2 is reciprocal of even degree with odd coefficient total.

For ANY such reciprocal polynomial T, the quotient (T+1)/(z+1) in F2[z] has exactly N/2 nonzero coefficients. To see this, let t_j be the coefficients mod2. The quotient coefficient at position i, 0<=i<N, is sum_{j=1}^i t_j. Reciprocity and sum_{j=1}^{N-1}t_j=1 give opposite values at the mirror positions i and N-1-i. Every pair contributes exactly one.

Now Q is odd (nonbase packet), so P_Q==1 mod2. Apply (4) to P_Q-T:

    (beta-1)N/2 <= ||P_Q||_1 + ||Phi_(2R0)||_1
                 <= 2^L M + ||Phi_(2R0)||_1.              (I)

In particular no complement of the packet is assumed fixed to obtain (I); its rightmost coefficient mass is a function of the radical only, not of m. It is strong when m is large relative to that coefficient mass, or the cyclotomic polynomial is flat. For two odd primes p<q, Phi_(pq) has coefficients in {-1,0,1}: up to degree <pq, the series 1/((1-z^p)(1-z^q)) has coefficients at most one by uniqueness of representation ip+jq<pq; multiply by 1-z, since the factor 1-z^pq does not affect these coefficients. Therefore for flat Phi_(2R0) with beta=5, N<=2^(H+L)+1 by (I).

Alternative complementary-multiplier inequality: write R0=vq with q prime and q not dividing v. Set A(z)=Phi_(2v)(z), D0=phi(v), T0=||A||_1. The cyclotomic identity A(z^m)T(z)=A(z^(mq)) gives a difference U=A(z^m)P_Q(z)-A(z^(mq)) vanishing at beta. For v>1 the reciprocal parity argument just given implies that the mod2 quotient of A(z^s)+1 by z+1 has weight s*D0/2. The mod2 carry quotient for U is the sum of the two quotients for s=m and s=mq, so its weight is at least the difference m(q-1)D0/2=N/2. Consequently

    (beta-1)m(q-1)D0/2 <= T0(2^L M+1).                   (J)

For v=1 A=z+1, the carry support is exactly m(q-1), and (A) applies. In particular for a single-five prime-power packet d=q^j, b q^j < 2^(H+L), independently of b, q, j and any other packets (by (C), m=bq^(j-1)). Equations (I),(J) complement the prior sparse term-count bounds; they need no uniform leaf or nonmodal-row hypotheses. They do not bound all radicals or all individual heights: large coefficient mass or foreign cost may allow large indices.

## 6. Link to cumulative cutoff in the preceding report

For an odd quotient of Section 3 with forest own charge W, put I_Q=mt-W>=1; the inequality follows since Q<beta^(mt), QF=beta^W M, F<2 and M>=2. Rewrite the same forest as the source for beta^(mt)+1 with direct foreign multiplier D'=(beta^m+1)D and M'=(beta^m+1)M (beta-coprime even). We use it as a local arithmetic identity, not as a genuine additional hub.

Now M'/beta^I_Q=(1+beta^(-mt))F>1 and <2(1+beta^(-mt))<beta for every odd beta>=3, mt>=3. The cumulative-path-cutoff proof therefore applies unchanged: even D', each row foreign multiplier even, and |cut value-1|<= M' beta^(visible charge) < beta^(I_Q+visible charge+1). For every nonempty antichain,

    min cumulative own charge <= I_Q + visible own charge.

Consequently if K positive charged vertices form r terminal-charge chains, and G_r is the recurrence in cumulative-path-cutoff-20261215,

    mt<=I_Q(1+G_r(K)),
    I_Q=floor(log_beta M') < m+log_beta M+1.                (K)

This holds for any quotient; K=0 is interpreted as G=0. With bounded r, this controls the index t from the distribution of positive charges and the local foreign multiplier relative to m. In particular for one charged chain, mt<=I_Q(K+1). No bound imposed on K or local M.

## 7. Binary-side carry constraint with a visible degree

For a binary source quotient Q=(2^(mt)+1)/(2^m+1), t>1 odd, use P_Q(z)=5^c prod P_r(z), P_v=5^w_v z^h_v prod_child P_q-1. Write Z=c+sum w_v, H=sum h_v, N=m(t-1). Since Q<2^N and QF=2^H5^Z with F<2, H<=N. If c=0, reduce P_Q mod5: a row w_v>0 becomes -1, erasing its descendants, and a visible pure row contributes exactly its height to the degree of the product. Thus the degree H0 is the total dyadic height visible above the first charged rows; no leading cancellation is possible in the field F5 (pure rows have h>=1). In particular 0<=H0<=H. If c>0 then P_Q is zero modulo5.

Take U=(1+z^m)P_Q-(1+z^(mt))=(z-2)R. If c=0, the top N-H0 coefficients of R in positions m+H0,...,mt-1 are -1,-2,-4,... read downwards modulo5, since above degree m+H0 the only nonzero coefficient of U modulo5 is the leading -1. If c>0, the same pattern covers all mt coefficients. The least absolute residues of successive powers of 2 mod5 alternate 1,2. Therefore

    floor(3(N-H0)/2) <= ||R||_1 <= 2(||P_Q||_1+1)         (L)

when c=0 (replace N-H0 by mt for c>0). Also N-H0>H-H0+Z log2 5-1 follows directly from QF<2^(N+1). This couples the charge-hidden binary height and incoming five charge to an explicit integral carry cost.

One can bound the last norm without enumerating antichains. In a node's tree define W_v its total five charge and B_v=||P_v||_1/5^W_v>=1 (the leading coefficient). Then B_v<=prod B_child+5^(-W_v). Pick one child per nonleaf, producing leaf-started paths. Inductively, absorb the additive correction into the selected child's path factor (all other factors >=1). A leaf starts with B_v=1+5^(-W_v). Thus

    ||P_Q||_1 <= 5^Z prod_paths (1+sum_{v on path}5^(-W_v)). (M)

The same path argument for the odd source gives ||P_Q||_1<=M prod_paths(1+sum 1/M_v), M_v the product of row foreign multipliers in v's complete subtree. Since M_v at least doubles upward, this is at most M prod_leaves(1+2/m_leaf), a refined optional replacement for 2^L M in the norm inequalities.

These are valid binary-side restrictions even when heights and charges are arbitrary. The right side of (M) can still grow with long pure paths, so (L) does not yet force a uniform upper bound on a or X.

## 8. Global odd-hub flow

Use the exact transfer interpretation from foreign-transfer-circulation-20261214. Each odd hub group outputs foreign product M_beta, so C_beta=log2 M_beta is its total log-weight foreign output. Inputs from other source groups plus log2 of its group abundance equal C_beta by exact cancellation. Transfers between odd hubs form a directed nonnegative flow. Treat binary incoming transfers plus the positive log-abundance of each group as external source input, and the dyadic output of the odd groups as external sink. Total sink weight <=a+1. After removing circular flow, decompose residual flow into source-to-sink paths. Let Z_cyc be the sum of cycle lengths times removed cycle weights, and d_max the maximum number of odd hubs traversed by a residual path (zero if none). Then sum C_beta<=Z_cyc+d_max(a+1).

Sum (F) over all odd repeated hubs to obtain the new global constraint

    sum_beta [ S(E_beta)+(k_beta+1)log2(beta-1)
                            -k_beta log2 3+1 ]
       <= 2 sum_beta C_beta
       <= 2 Z_cyc+2 d_max(a+1).                            (N)

For sole-five use the stronger explicit (G) and no odd-hub circulation. For several moving odd hubs no control on Z_cyc, d_max or a is asserted. Combining (N) with the prior weighted-radical flow inequality retains the larger lower bound.

## 9. Exact arithmetic checks and remaining uncertainty

check.py uses Python standard library only. It tests polynomial division/norm, forest norm including weighted paths, synthetic parity correction at odd bases, reciprocal half-weight, mixed complementary multiplier, actual local quotient and known UPN source examples, binary modulo-5 visibility and carry, and divisor-chain optimization against every permutation for small multiset sizes. Two byte-identical completed runs. Synthetic representations satisfy the arithmetic conditions tested but are not claimed to be prime forests or new UPNs. The three local odd-quotient examples are ordinary-admissible local forests, not asserted simultaneously disjoint from the lower-source forest of a UPN. No bounded exponent enumeration is invoked to prove the universal inequalities.

Sources: original https://www.erdosproblems.com/1052 ; formal original open statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; exact assigned H2 and R1/R2 steps open on retrieval https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; selected prior reports weighted-packet-gap-20261214, foreign-transfer-circulation-20261214, cumulative-path-cutoff-20261215, zero-charge-quotient-rigidity-20261207, pure-quotient-closure-20261209, packet-local-modal-charge-20261215, prime-index-root-mass-20261215, derivative-denominator-20261207. This review is selective, not a complete independent archive-wide or literature priority audit.

Genuine all-size advance: local parity-carry cost, optimized divisor-chain weighting, mixed-packet reciprocal parity and quantitative binary carry visibility; (N) links the odd-side cost to the binary sink and moving-hub circulation. The two unbounded regimes (unbounded X and fixed-X binary leaf/nonmodal escape) are not eliminated. No complete H2 or Erdős 1052 proof is claimed.
