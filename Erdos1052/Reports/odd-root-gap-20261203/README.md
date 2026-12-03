# Erdős 1052 — odd-five-exponent root-gap bounds and a prime-power child-product theorem

2026-12-03 JST. **Original H2 remains open.** M = mathematical proof; C = executed exact arithmetic controls; O = open. Unchanged target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Starting shared ledger blob `301959f27f1a42bd89afaf8e23181c44d5c25770`; LEDGER_SOURCE.txt blob `2af18641bc79b67323f67bc34727402349b5560e`, source `415f59307cc1fdff4b94a752a5bb85cc0a4c4b44`; VERIFICATION.md blob `bcec3ec0a1c0ed584594f683baf2ca583a594cfb`. The eight SHA256 entries of the preceding root_pairing archive were checked; its full replay and the preceding even-e proof are not counted as new. This report's odd-e theorems are independent of that previous finite exclusion. No change to official target, assignment, lease, or submission. Novelty relative to accessible research; no literature-wide priority claim.

## 1. Exact setting

Assume positive a,e, distinct ordinary primes P other than 2,5, and

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.    (E)

Here e>1 is odd and gcd(e,15)=1; the original H2 in addition has e>=41 and gcd(e,105)=1. Ordinary prime valuations give unique supply and the complete disjoint two source forests. Let X=v5(2^a+1)+sum_D2 w_p, Y=sum_D5 h_p, h_p=v2(p+1), w_p=v5(p+1). As previously proved, 2^Y<5^X<2^(Y+1), Y<=a, X<=e, e=X+sum_D5 w_p. Because e is odd, 3 is a source root of D5, with h=2,w=0 and no ordinary children. No other ordinary vertex can supply 3, so every p in P other than 3 is 1 mod3; a is even. Thus all ordinary child products of nonbase five-source roots are 1 mod3.

Use C_d=Phi_(2d)(5) for d|e, so C_1=6 and their product is 5^e+1. For d>1, C_d is odd and coprime to 5 (in the Mobius formula v2 of each 5^f+1 is 1, and sum of Mobius coefficients is 0). Its roots are distinct ordinary primes. For p|C_d, ord_p(5)=2d: p divides 5^d+1, and if its order were 2d' with a proper divisor d'|d, p would also divide 5^d'+1, duplicating supply from a different packet. In particular p>=2d+1. The packet is nonempty (normalization bound in section 5, or cyclotomic product). Write

    p+1=2^h 5^w J,   d | (2^(h-1)5^w J-1),                       (1)

where J is the product of all ordinary immediate children of p. These J are odd and coprime to 15, with distinct ordinary prime factors; all J for distinct roots have disjoint factors by (E). Define M_d=prod_(p|C_d) J_p and M5=prod_(d|e,d>1) M_d (same direct-child definition as earlier even-e reports, now base3). Let s_R be the number of all nonbase five-source roots, H_R the sum of their h. All their children and all other nonroot five vertices are disjoint from these roots.

## 2. M1 — pure-high-root dichotomy (all odd e)

By quadratic reciprocity, 5 is a quadratic residue modulo an odd prime p!=5 exactly when p=1 or4 mod5. If a root has w>0, then p=-1 mod5, so 5 is a square modulo p. If h>=2, p=3 mod4 and (p-1)/2 is odd, so ord_p(5) would be odd, impossible. Thus w>0 implies h=1. As p=1 mod3 and J=1 mod3, h+w is odd. Mixed roots (w>0) therefore have h=1 and even w>=2. Pure roots (w=0) have odd h. For a pure root h>=3, p=3 mod4 and ord_p(5) even imply 5 is a quadratic nonresidue, so p=2 or3 mod5. We call these high pure roots; this designation says nothing about whether their ordinary children are empty.

Put k=d/rad(d), eps=mu(rad(d)); k odd and eps=+-1. The Mobius formula

    C_d=prod_(f|d)(1+5^f)^mu(d/f)

implies C_d=1+eps*5^k mod5^(2k): the smallest f with nonzero coefficient is k, all other such f are >=3k, and the inverse of 1+5^k is 1-5^k modulo 5^(2k). In particular C_d=1 mod5 and v5(C_d-1)=k.

Call a packet GOOD if some root has J>=d+1, BAD otherwise (all 1<=J<=d). If all roots are mixed, their number is even by C_d=1 mod5. Let m=min w, positive even. Expanding the product of roots as prod(1-2*5^w J) gives m<=k and hence m<k, since k is odd. Reducing modulo5^(m+1) shows sum of J over the minimum roots is zero mod5. Since every J is a five-unit, there must be at least two distinct minimum roots. Their J are congruent modulo d by (1) and gcd(5,d)=1; they are different because h=1,w=m. Thus one J>=d+1, so the packet is GOOD. A pure root with h=1 also gives J>=d+1 from (1) (J=1 would give p=1).

Consequently a BAD packet contains at least one pure root, all its pure roots have h>=3, and their number l is even: the mixed roots are quadratic residues mod5, the high pure roots are nonresidues mod5, and C_d=1 mod5. Hence l>=2. Moreover every squarefree packet (k=1) has a pure root, since otherwise the positive even minimum would be <=1. This proves the dichotomy for arbitrary d and e, with no bound on roots, their sizes or their charges.

## 3. M2 — differences of high pure root valuations, rather than their magnitude

In a BAD packet, list the high pure roots by increasing h as (h_i,J_i), i=1..l. The h_i are distinct: for equal h, (1) forces J_i=J_j mod d, and 1<=J_i,J_j<=d forces equality and hence identical labels. All h_i are odd, so differences are positive even integers. For i<j subtract (1) for the two roots and cancel the 2-unit modulo d:

    d | (2^(h_j-h_i) J_j - J_i).

The expression is nonzero (J_i odd, h_j>h_i). It is >-d since J_i<=d, so as a nonzero multiple of d it is >=d. Therefore

    d+1 <= d+J_i <= 2^(h_j-h_i) J_j.                              (2)

This involves no bound on either h_i itself. Let g_d be the minimum adjacent difference. Then d+1<=2^g_d M_d. Also multiplying (2) over adjacent pairs gives

    (d+1)^(l-1) <= 2^(h_l-h_1) prod_(i=2..l) J_i.                (3)

For every high pure root, (1) gives 2^(h_i-1)J_i>=d+1. Put E_d=sum_(i=1..l)(h_i-1). Then

    (d+1)^l <= 2^E_d prod_(i=1..l) J_i <= 2^E_d M_d,
    (d+1)^2 <= 2^E_d M_d.                                        (4)

For GOOD packets use d+1<=M_d and set g_d=E_d=0. Let G=sum g_d, E_B=sum E_d, M_B product of M_d over BAD packets, tau=tau(e). The divisor identity prod_(d|e)d=e^(tau/2) follows by pairing d with e/d, including a possible square-root fixed point. Multiplication yields the integer inequalities

    e^tau < M5^2 * 2^(2G),
    e^tau * M_B < M5^2 * 2^E_B.                                  (5)

In particular e < M5^(2/tau)*2^[2 min(G,E_B/2)/tau]. If every packet has at most one high pure root, then every packet is GOOD, so e < M5^(2/tau) <= M5. At the top d=e alone, let g_e=0 for GOOD and the least difference for BAD. Then

    e < M5 * 2^g_e.                                               (6)

This is an explicit odd-e cap conditional on a direct-child product and only a difference of h values. It remains valid if all h values become arbitrarily large by common shifts. If M5<=e, the top is necessarily BAD, and g_e is even and >=ceil(log2((e+1)/M5)); (3) also gives e < [2^(h_l-h_1) M_e]^(1/(l-1)). The bounds are not absolute unless the relevant parameters are bounded.

### Coupling with the actual budgets
E_B<=H_R-s_R<=Y-2-s_R<=Y-tau-1, so e^tau < M5^2*2^(Y-tau-1). Remove all true roots, including base3, from D5. The remaining forest has roots exactly the immediate ordinary children counted in M5; no other children lost. Write W_in for the sum of w at all its vertices. Telescoping gives M5*F(S)=2^(Y-2-H_R)*5^W_in with F(S)>=1. Using (4)-(5),

    e^(tau/2) < M5*2^((H_R-s_R)/2)
               <= 2^(Y-2-(H_R+s_R)/2)*5^W_in
               <= 2^(Y-tau-1)*5^W_in
               < 5^(X+W_in)/2^(tau+1).                           (7)

Hence e < [5^(X+W_in)/2^(tau+1)]^(2/tau). This gives a sharper conditional X-cap for composite e with little five charge below its true roots; it does NOT bound W_in or X. For odd e a is even. By the prior binary direct-child result (M2 product of immediate children of binary roots), 2^a+1<=10^e M2^2; consequently (6) also gives a < (2^g_e*M5-1) log2(10)+2 log2(M2). This last inequality uses the previous result as an input, not a new proof of it.

## 4. M3 — a prime-power root cap with no bound on h or w under a mixed-product congruence

Let d=q^j|e, q odd prime, j>=1. Put t=v2(q-1), P_m=prod_(w>0 roots in C_d) p. The empty product is 1. The exact quotient

    C_d=(5^(q^j)+1)/(5^(q^(j-1))+1)

has v2(C_d-1)=1+t: subtract 1, use the denominator's valuation 1 and v2(5^n-1)=2+v2(n), a direct consequence of 5=1 mod4 and repeated factorization of a difference of squares. This equality is independent of j.

Assume the additional condition

    P_m=1 mod 2^(t+2).                                            (8)

If the packet is GOOD, some J>=d+1 and the following bound already holds. If BAD, there are an even number of high pure roots. If all their h>=t+2, their product is 1 mod2^(t+2); then (8) contradicts v2(C_d-1)=t+1. Therefore one high pure root has 3<=h<=t+1. (For t=1 this is impossible, so the packet must be GOOD.) Since q^j=1 mod2^(h-1) and 2^(h-1)J-1=d L with L>=1 by (1), reducing this equality modulo2^(h-1) gives L=-1 mod2^(h-1). Thus

    J >= [(2^(h-1)-1)d+1]/2^(h-1) >= (3d+1)/4,
    d < (4/3) J.                                                  (9)

The selected root is genuinely internal since J>1. This establishes a cap on a prime-power packet's exponent independent of the magnitude and number of all its other h,w. Condition (8) is automatic if all roots have w=0; no purity assumption on descendants. It is also automatic if all mixed roots are leaves and t<=2: such a leaf has p=2*5^w-1 with even w>0, so v2(p-1)=3+v2(w)>=4. More generally, for mixed leaves q|5^w-1 from (1); if v2(ord_q(5))>=t-1 then 3+v2(w)>=t+2. In all these cases (8) holds. If the condition is not known, (9) must not be applied to a BAD packet. In fact such a BAD packet with min h>t+1 must have v2(P_m-1)=t+1, since its pure roots contribute 1 mod2^(t+2).

### Global consequences of (9)
For each q^m exactly dividing e, if the maximal prime-power packet is GOOD or satisfies (8), selecting the J from (9) gives

    e < (4/3)^omega(e) M5.

In original H2 every q>=11, and selected J>=(3*q^m+1)/4 and coprime to 30 implies J>=11. Since (4/3)^8<11, the disjoint products give the simpler explicit cap

    e^8 < M5^9.                                                   (10)

If the criterion holds for EVERY prime-power layer q^j|e, multiplication over j yields

    M5 > (3/4)^Omega(e) prod_(q^m||e) q^[m(m+1)/2]
        > prod_(q^m||e) q^[m^2/2],
    prod_(q^m||e) q^(m^2) < M5^2.                                 (11)

The last strict step uses (3/4)*sqrt(q)>1 for q>=3. Hence m<sqrt(2 log_q M5) for each q. If e=q^m with m>=2 and the criterion holds at both top and first layers, J_top>3e/4 and J_first>=3 imply M5>e. These hypotheses are not asserted universally. In particular the odd-e obstruction involving mixed-root products and unbounded h gaps is still open.

## 5. M4 — odd-e exact divisor filter with the root five charge eliminated

For arbitrary d>1|e, let n=phi(d), s count all roots of C_d, H=sum root h, W=sum root w, J=M_d, delta=n-W, A=2^(H-s)J. Mobius normalization rho=C_d/5^n satisfies 19/24<=rho<=24/19. To prove it, use the product of (1+5^-f)^+-1. All f are distinct positive odd integers; sum 5^-f<=5/24. Since prod(1-x_i)>=1-sum x_i and 1/(1+x_i)>=1-x_i for 0<=x_i<1, both rho and its reciprocal are >=19/24. This also proves C_d>1. From the exact root product and (1),

    5^delta = 2^H J P0/rho,
    P0=prod_(p|C_d)(1-1/(p+1)).

Every p>=2d+1>=7, and C_d<=5^d+1, so s<d; otherwise (2d+1)^d>5^d+1. Therefore P0>=1-s/(2d+2)>1/2. Together with the normalization (P0<1),

    (19/48)*2^H J < 5^delta < (24/19)*2^H J.                     (12)

The upper/lower endpoint ratio 1152/361<5 implies at most one integer delta. Also 2^s P0>= (7/4)^s >24/19, so 5^delta>A>=1 and delta>=1. Multiplying (1) over roots gives 5^W A=1 mod d. Since gcd(5,d)=1, Euler gives 5^n=1 mod d, and therefore

    d | 5^delta - 2^(H-s)J,
    0<5^delta - 2^(H-s)J.                                        (13)

Thus given s,H,J, first use (12) to determine delta or reject; then d must be a divisor of a known strictly positive integer (13), and W=phi(d)-delta is determined. This extends the previous even-e root filter to odd e, with no assumed cap on W. It is not a bound on the free inputs H,J themselves.

## 6. Verification and limitations

`audit.py` and `verify.py` are standard-library exact integer/Fraction programs. They are finite regression controls for the written algebraic proofs, not extrapolated proofs of universal statements. The first enumerates primes <=500000 using a smallest-factor table and order reduction; the second uses an independent sieve and lists all divisors of the odd part of p-1 to recover exact order. Both confirm 7759 qualifying prime/order controls, 1081 mixed roots and 6479 high-pure-order cases (before forest parity exclusions), 525 locally eligible root labels. Recursive cyclotomic quotients in the independent verifier match 133 Mobius normalizations and 98 prime-power valuation controls. Four complete small factorizations (d=7,11,13,19) verify (12)-(13); none satisfies all local forest residue hypotheses, so no actual H2 sample is claimed. No actual small BAD high-root pair was found in the range. Synthetic integer tests explicitly preserve the relevant congruences and odd J, but need not be prime or realize (E): 126775 gap comparisons and 1043 multiple-root sequence checks, independently by enumerating odd J rather than inversion; 80000 synthetic packet tuples with 4392 coefficient matches (4356 GOOD,36 BAD); 319 divisor-product controls. Prime-power child comparison 530 cases, mixed leaf/order lifting 1184 controls, independently checked. An initial synthetic gap test allowed even J and failed because the two formal labels could coincide; corrected to preserve odd J (an actual hypothesis). No actual-prime or theorem counterexample was inferred from that invalid test.

All selected independent counts match; the random synthetic packet tests are primary-only, deterministic seed 1052. Standalone reproduce.py repeats the independent arithmetic controls without needing audit.json. The full RUN.sh repeats all three programs, compares JSON and verifies SHA256. Lean/lake not installed in the authoring container; no new kernel acceptance, axiom audit, official proof, or official submission. No claimed unconditional upper bound on M5, M2, X, a, or e. The conditions (8) and bounded g_e are explicit outstanding sufficient conditions, not facts about all solutions. The prior even-e theorem e<M5 is retained as previous work. X33/39/45/51 are not newly closed. Next seek an actual universal bound on the odd-e high-pure gaps or a contradiction between the mixed-product congruence failures and the two-source budgets; avoid merely enlarging an exponent sieve.

References: [unchanged H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2); [previous root-pairing proof](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/root-pairing-20261203/README.md); [direct-child proof](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/child-product-20261203/README.md); [Shoup, A Computational Introduction to Number Theory and Algebra, quadratic reciprocity, Example 12.1](https://www.shoup.net/ntb/ntb-v2_0.pdf); [cyclotomic polynomial Mobius product](https://mathworld.wolfram.com/CyclotomicPolynomial.html). The number-theoretic facts used are ordinary unique factorization, multiplicative orders, Euler, quadratic reciprocity, Mobius inversion, elementary lifting at 2 and rational product inequalities.
