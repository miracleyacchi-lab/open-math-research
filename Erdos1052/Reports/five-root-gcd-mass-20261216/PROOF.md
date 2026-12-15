# Five-source root-leaf gcd mass and descendant-charge budget
2026-12-16 JST. New in the assigned odd-a single-five H2: simultaneous gcd bound for ALL true leaf roots, BCZ asymptotic zero mass even for unbounded leaf counts, fixed-child-alphabet mass escape, packet-local order restrictions and a convex internal-root descendant budget uniform in the number of internal roots. Exact elementary inequalities plus a separately identified classical (ineffective) theorem. No absolute X cap or full H2 closure.

## 1. Exact setting
Use the established odd-a stratum e=4 mod8, e>=41, X=sum five charges on binary side, Y=floor(X log_2 5). Delete isolated binary root 3 and the complete five base 313->157->79. The remaining five true root product Q=(5^e+1)/626 is squarefree and the complete ordinary forests are disjoint. The nonbase total budgets H=Y-6, W=e-X-1. Each ordinary row p+1=2^h 5^w J with J the product of distinct immediate children. Every five true root has h=1, p=1 mod8, and w even (all p=1 mod3, since 3 has unique binary supply). No true root is a zero-charge leaf, which would have p=1. Write e=4u, u odd. Each root of Q_d=Phi_(2d)(5^4), d|u,d>1, has ord_p(5)=8d by unique multiplicity-one supply, hence p divides 5^(4d)+1. Write L for all nonbase true leaf roots, W_L=sum_L w.

## 2. Simultaneous leaf gcd, independent of leaf count
For a true leaf root p=2*5^w-1, 5^e=-1 mod p implies 2^e=(-1)^w=1 mod p. Thus the distinct product P_L divides gcd(2^e-1,5^e+1); and 5^w<p. Set g=gcd(a,e)=gcd(a,u) (odd). Since e/g is even and a/g odd, gcd(2^e-1,2^a+1)=2^g+1: if p^k divides both, the order of 2 mod p^k divides gcd(e,2a)=2g and does not divide a, and (2^g)^2=1 mod p^k, so 2^g=-1 mod p^k (p odd); converse immediate. Unique ordinary supply rules out every prime in 2^a+1 from L. Thus
    P_L | gcd((2^e-1)/(2^g+1), 5^e+1),
    W_L ln5 <= ln P_L <= ln((2^e-1)/(2^g+1)) < (e-g) ln2.   (1)
The empty L case also satisfies (1). In particular leaf-root log mass is at most theta e ln5 with theta=log_5 2<1/2; a positive fixed fraction of source log mass must reside at internal roots (even without external theorem).

For fixed multiplicatively independent positive integers A,B>1, the Bugeaud-Corvaja-Zannier theorem (2003) gives ln gcd(A^n-1,B^n-1)=o(n). Apply to A=2,B=5,n=e after using 5^e+1 | 5^(2e)-1, or directly n=2e since 2^e-1 | 2^(2e)-1. Therefore uniformly over all actual solutions,
    ln P_L=o(e), W_L=o(e), ln(product internal true roots)=e ln5-o(e). (2)
Uniform means controlled by a fixed function of e, not by root count. This is unconditional but ineffective: no computable threshold from this theorem is claimed.

More generally put C_p=2J_p for true roots (including leaf roots). For every fixed integer M>=2, group all roots with C_p<=M according to C. Since 5 does not divide C, C>=2 is multiplicatively independent of 5. The same modular reduction gives p|(C^e-1). Thus
    product_{C_p<=M} p | product_{2<=C<=M, C even, 5 not dividing C} gcd(C^e-1,5^e+1).
BCZ for finitely many fixed bases yields ln(product_{C_p<=M} p)=o_M(e). Consequently for any fixed B, almost all log mass of five true roots is carried by roots with an immediate child prime >B: those without such a child have C<=2 product_{q prime<=B,q not in {2,5}}q, a fixed integer by multiplicity one. This does NOT bound the number of large children or their charges; no uniformity as B grows with e is claimed.

## 3. Local packet and binary index coupling
For each d|u,d>1, repeat (1),(2) for the roots of Q_d with E_d=4d instead of e (and g_d=gcd(a,d)); p divides 5^(4d)+1. Then
    ln P_(L,d) <= (4d-g_d)ln2, and ln P_(L,d)=o(d)
as d->infinity uniformly independent of the ambient e,a. Mobius inversion yields ln Q_d=4 phi(d) ln5 + error, |error| <= sum_(j>=1) 5^(-4j)=1/624. Thus for any fixed delta>0 and phi(d)>=delta*d, the log fraction of leaf roots tends to zero, in particular along arbitrary prime-power packets. For arbitrary d without this ratio restriction use the GLOBAL statement (2); no uniform relative packet estimate for phi(d)/d->0 is inferred.

For an individual true leaf root at d, set g'=gcd(d,w). From 2=5^(-w) mod p, the exact order is ord_p(2)=8d/gcd(8d,w). As w even, ord_p(2)=4d/g' if v2(w)=1, =2d/g' if v2(w)=2, =d/g' if v2(w)>=3. These three kinds divide 2^(2d/g')+1, 2^(d/g')+1, 2^(d/g')-1 respectively. In particular
    w g' < 4d log_5 2,
and d does not divide w: if it did, ord_p(2) would be 4,2,1 respectively, impossible for ordinary p>5. Also if v2(w)=2 then d/g' cannot divide a, since otherwise p divides 2^a+1 (a odd, d/g' odd) and has a duplicate supplier. This is an explicit cross-index obstruction, valid for arbitrary odd d and a. If 5|d then p=1 mod5 would contradict p=-1 mod5, so no leaf; otherwise ord_d(5)|w since p=1 mod8d gives 5^w=1 mod d. These independent congruences and the order relation can be combined with the square bound below.

## 4. Stronger root coefficient inequalities (elementary)
Let any root p=C5^w-1, w>0,C>=2, p|5^N+1, N=4d (or N=e), C=2J. As p<=5^N+1, w<N. Write N=kw+r, 0<=r<w. Then p|(5^r+C^k). If k=1 this positive integer is <=5^(w-1)+C<p, impossible. Hence w<=N/2. Moreover
    C^k >= C5^w-1-5^(w-1) >= (4/5) C5^w,
since C>=2 and 5^w>=5. Thus
    (k-1)ln C >= w ln5 - ln(5/4).
Since (5/4)^7<5, take c=1/7. Using k<=N/w gives
    (w^2-cw)/(N-w) <= log_5 C.                           (3)
In particular for a leaf C=2, w^2-cw <= (4d-w) log_5 2. If 5 does not divide d, any leaf needs w>=ord_d(5), so a necessary condition is
    ord_d(5)^2 <= (4d-ord_d(5)) log_5 2 + ord_d(5)/7.
This sharpens the earlier square-law leaf test by using the residual N-w (not N). No assumption on order distribution.

## 5. Global convex descendant budget, all root counts
Let K be the number of positively charged INTERNAL five true roots, and U=sum of their own charges. Let D be sum of five charges of ALL proper descendants of true roots (not root charges). Then U=e-X-1-W_L-D. For a selected root p_i write N_i=ord_(p_i)(5)/2<=e, C_i=2J_i, w_i>=2. The complete child subtrees are disjoint. A child subtree with smooth budget 2^H'5^W' has root label <=2^H'5^W' by exact ordinary cancellation. Therefore
    sum_i log_5 C_i <= H log_5 2 + D <= X+D.
Since (w_i-c)^2 <= w_i^2-cw_i, (3) and weighted Cauchy yield
    (U-K/7)^2 <= (sum_i(N_i-w_i)) (X+D)
               <= (Ke-U)(X+D).                         (4)
For K=0, U=0 (4 holds trivially). Put B=X+D, ell=1+W_L; U=e-ell-B. If K>=1, cancel B^2 in (4) to obtain
    (e-ell-K/7)^2 <= ((K+1)e-ell-2K/7) B.               (5)
Denominator is positive: equals (Ke-U)+2(U-K/7)+B, and all terms nonnegative, first and last positive. Thus a fully explicit necessary bound is
    X+D >= (e-1-W_L-K/7)^2/((K+1)e-1-W_L-2K/7).
If K=0 then X+D=e-1-W_L exactly. K<=H/2 by disjoint internal root+child pairs. Also K=o(e) uniformly, since K distinct root primes with product <=5^e+1 have product >=(K+1)!, forcing K/e->0. By (2), W_L=o(e) uniformly. In (5), numerator=(1-o(1))e^2 and denominator <=(K+1)e. Including K=0,
    (K+1)(X+D) >= (1-o(1))e,                             (6)
UNIFORM even when K grows arbitrarily with e. This is stronger than applying root square estimates to all roots (including unbounded true-root leaves) in the regime where only internal charged root count is small. For bounded K=k and X=o(e), D/e>=1/(k+1)-o(1); leaf concentration cannot prevent macroscopic charge from entering descendants. More generally if D<=c0 X for fixed c0>=0, K<=H/2 and (6) imply
    e <= ( (1+c0)log_2(5)/2 + o(1) ) X^2
along e->infinity. This is a conditional exponent bound, not absolute transfer boundedness. In (5) the exact elementary upper bound W_L<(e-g)log_5 2 gives an effective version without BCZ, whenever its substituted numerator is estimated nonnegatively; the (1-o(1)) coefficient uses BCZ.

## 6. Sources and scope
- Bugeaud, Corvaja, Zannier, "An upper bound for the G.C.D. of a^n-1 and b^n-1", Math. Z. 243 (2003), 79-84, DOI https://doi.org/10.1007/s00209-002-0449-z . Theorem statement also in https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-01.pdf (Theorem 2).
- Established odd-a stratum and exact budgets: https://github.com/miracleyacchi-lab/open-math-research/tree/829cf7ef5e471fba9b0bf09cd1a6155f66ff2925/Erdos1052/Reports/odd-index-frontier-rational-20261216
- Exact source root order and low-root-charge prior: local low_root_charge/PROOF.md. Earlier arbitrary internal marked charge square bound: local internal_order_budget/PROOF.md. Root square bound is not claimed newly discovered; the new residual-denominator refinement plus aggregate gcd elimination of leaf roots give (5),(6).
- Assigned node https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
Exact finite regressions check gcd/order and algebraic inequalities only, not BCZ, and do not certify arbitrary UPN absence. The asymptotic statement requires no conjecture but is ineffective. X, D and K can grow; (6) does NOT preclude simultaneous growth. No Lean or official submission.
