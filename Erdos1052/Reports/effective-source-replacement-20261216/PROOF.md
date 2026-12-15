# Effective source replacement at b^g-l: signed simultaneous approximation without charged-ancestor protection
2026-12-16 JST. Continuation of auxiliary-packet-dispersion-20261216 and simultaneous-root-norm-20261215. New elementary effective inequalities at arbitrary growing marked complexity, including arbitrary unprotected binary row heights and modal runs. Grouping equal selected exponents gives weighted dimension instead of raw number of marks. Extends to selected repeated words (all periods on five, odd periods on binary). No absolute X cap or Lean/official verification.

## 1. Exact source setting
Assigned odd-a single-five UPN stratum a odd, e=4 mod8. Ordinary distinct primes outside 2,5 have unique supply and p+1=2^h5^w prod(children), h>=1,w>=0. Delete the full fixed root 3 from binary, and 313->157->79 from five. Source product Q=(b^E+1)/G with (b,E,G,l)=(2,a,3,3) or (5,e,626,2). Here l prime, l|G, l does not divide b, and l<=3. Nonbase smooth budgets H2=a-Y-2,W2=X,H5=Y-6,W5=e-X-1, Y=floor(X log_2 5). Same source description applies to any odd E|a, E>1, or E=4d with d|e/4, E>4, using local budgets and fixed deleted trees, since the source factors divide the original numerators and their ordinary support is unique.

## 2. An elementary source replacement lemma (weighted degrees)
Let b=2 or 5, l=3 or 2 respectively. Let G>=1 be integer divisible by l, E>=1, P,Q in Z[z_1,...,z_m] nonzero, with degree in z_i of both at most d_i>=1. Let u_i>=0 integer with sum_i d_i u_i<=B E, where B=1 or 2. Suppose
    G P(b^u)= (b^E+1) Q(b^u).
Set C=max(1,||P||_1,||Q||_1), and
    T=prod_i (4 max(1,m) d_i)
(empty product 1). Pigeonhole: partition [0,1)^m in coordinates into L_i=4 max(1,m)d_i intervals. Among T+1 fractional part vectors of j*u_i/E, j=0,...,T, two share a box. Take their positive index difference t, 1<=t<=T, and the difference q_i of the integer parts. Then q_i>=0, |t u_i/E-q_i|<1/L_i. Consequently sum d_i q_i<=B t (integer, error sum<1/4; for m=0 t=1). Write g=floor(E/t), s=E-tg, 0<=s<t, and r_i=u_i-g q_i. Then
    sum_i d_i |r_i| <= (g+1)/4+B t.                       (1)
Indeed r_i=(t u_i-E q_i+s q_i)/t and the total absolute first portion is <E/(4t) for m>0. The same weak inequality holds for m=0. Set D=sum_i d_i max(-r_i,0) and R+=sum_i d_i max(r_i,0). Let Z_i=l^q_i b^r_i in Z[1/b].

If g<3 then E<3t, so the bound below already holds. Otherwise use modulus M=b^g-l, a positive integer prime to b, and M>=b^g/2 (b^g>=2l). In Z[1/b] reduce b^g to l; then Z_i is congruent to b^u_i and b^E+1 to l^t b^s+1. Define
    J=b^D [G P(Z) -(l^t b^s+1) Q(Z)].
This is an INTEGER by the degree bounds and is divisible by M. Suppose Q(Z) is nonzero modulo l (well-defined in Z[1/b]). Then J is nonzero modulo l, specifically J == -b^D Q(Z) mod l since l|G, t>=1. This is the essential new protection: no approximation denominator parity, charged-ancestor or primitive-root assumption. In particular Q=1 always works, and if Q mod l is a nonzero constant the condition is automatic. No coprimality of M with l required (indeed it is coprime).
    |J| <= C(G+2) l^(Bt) b^(D+R_++s)
         <= C(G+2) l^(Bt) b^((g+1)/4+(B+1)t).
Compare b^g/2<=M<=|J|, and use log_b(2(G+2))<=log_b G+3, log_b l<=2:
    (3/4)g <= log_b(G C) + (3B+1)t+13/4.
Since E<t(g+1), this proves
    E <= 2 T [ log_b(G C) + (3B+1)T+5 ].                  (2)
This holds for every m and d_i, including growing dimensions, provided the nonvanishing condition holds for the chosen pigeonhole approximation. In B=1,Q=1 case coefficient 4 before T; B=2 template case coefficient 7. The key distinction from the previous Laurent norm is using b^g-l as a new modulus and the exact FULL SOURCE equality rather than divisibility by any particular true-root prime. No external Diophantine theorem, ineffective constant or factorization of E is used.

## 3. Unprotected binary marks and explicit residual bound
Choose at most K disjoint marks in nonbase binary forest of section 1: individual rows (even partial heights) or contiguous unary modal chains with multiplier 2 each step, arbitrary length. H0=sum unselected dyadic heights, X entire five charge. Replace selected own exponent u_i by z_i=2^u_i. Selected base row polynomial is 2^(h-u)5^w z_i prod child-1. Modal run length u maps lower label p to z_i(p-1)+1. Nonselected rows evaluate usual recurrence. Multiplication over roots gives integer multiaffine P, actual value (2^a+1)/3. Polynomial norm multiplies over children; unselected row factor m+1<=2m paid by h>=1, selected base row factor 2*2^(h-u)5^w, modal run factor 3. Thus
    log_2 C<=2 H0 + X log_2 5 + K log_2 3.
Selected exponent sum<=a. Applying (2) with Q=1, B=1, gives for T_K=(4 max(1,K))^K,
    a <= 2 T_K [2 H0+ X log_2 5 +(K+1)log_2 3+4T_K+5].   (3)
There is no restriction on any ancestor or residual tree shape. Equivalently
    H0 >= a/(4T_K) - [X log_2 5+(K+1)log_2 3+4T_K+5]/2.
For fixed K and X=o(a), liminf H0/a>=1/(4T_K); previous full smooth dispersion without X=o(a) remains stronger in scope and is not superseded. Equation (3) applies to any odd divisor E|a with X replaced by the packet-forest's total five charge. It is effective even at increasing K. For the full compressed forest H0=0 it gives an exponent bound single-exponential in K log K times X, not an absolute a bound.

## 4. Five own-charge marks, grouping repeated exponents
Choose at most K arbitrary individually marked positive own w portions in the nonbase five forest (w>=0 overall); W0=sum unselected five charge. Each base coefficient is 2^h5^(unselected w). It is >=2 even at a selected row; norm factor <=3^h5^(unselected w). Thus log_5 C<=W0+(Y-6)log_5 3. With Q=1 and B=1,
    e <= 2 T_K [W0+(Y-6)log_5 3+log_5 626+4T_K+5].       (4)
Equivalently W0>=e/(2T_K)-(Y-6)log_5 3-log_5 626-4T_K-5. In e/X->infinity fixed K, liminf W0/e>=1/(2T_K). Applies also to E=4d|e, d>1, with local H replacing Y-6.

**Grouping improvement on both sides:** if the K individual marked own exponents (including pure modal run lengths for binary) take only m distinct values u_i with multiplicities d_i, use one variable z_i for every mark of that value. Each occurrence originally multiaffine and independent, hence degree <=d_i after identifying variables; sum d_i u_i unchanged and coefficient norm never increases. Consequently (3),(4) hold with T_K replaced everywhere by T=(4m)^m prod_i d_i (m>0, T=1 if no marks). This can be polynomial in K when m fixed (T<=(4K)^m). Especially, if all selected exponents equal, T=4K, not (4K)^K. No primality or bounded multiplicity hypothesis. The K inside the binary coefficient norm remains the number of marks, not m.

For K>=1, write R_2=H0+X+1, R_5=W0+X+1. Using log_2 5<3, log_2 3<2, log_5 626<5, Y log_5 3<= X log_2 3<2X, and K<=T_K, equations (3),(4) imply
    a <=32 R_2 T_K^2,   e <=32 R_5 T_K^2.                 (5)
For K=0 they imply same with T_0=1. Thus in any sequence E/R_i->infinity,
    K log(4K) >= (1/2) log(E/(32 R_i)),
and in particular K=Omega(log(E/R_i)/log log(E/R_i)) (for sufficiently large ratio). This addresses growing mark counts but does not imply they cannot grow.

## 5. Arbitrary selected repeated words (five), odd-period ones (binary)
Allow disjoint individual own-exponent marks as above and contiguous exact repetitions of a word of t_j>=1 smooth even multipliers, r_j>=1 repetitions, with variable periods. All word rows in a selected block are selected in own-axis residual mass. Count K'=I+sum_j(t_j+1), I count individual raw marks. Each of the t_j word own exponents has its own variable and the total block own exponent has one additional variable. The full smooth repeat power U includes the actual cross multiplier as a coefficient. When word M=m_1...m_t, V=1+m_t+...+m_t...m_2, the affine block is p -> U p - V(U-1)/(M-1). Represent subtree value by numerator P_c and denominator Q_c, and after block take
    P'=U(M-1)P_c - V(U-1)Q_c,  Q'=(M-1)Q_c.
At ordinary row use numerator m prod P_c - prod Q_c and denominator prod Q_c. Multiply all root numerators and denominators. Actual values give P/Q=(b^E+1)/G, Q!=0. Each distinct variable occurs only in one operation and has degree <=1 in both P,Q, including period variables (M,V multiaffine) and U. Sum of own exponents counted in all variables <=2E: each selected repeated block counts its full exponent plus one period's exponent, no overlap of selected parts. Thus B=2 in (2). If grouping equal variables, same multiplicity method works with sum d_i u_i<=2E. For K'=0 trivial empty representation possible.

Cross coefficient mass: for a block whose period has cross mass A (exponent in c, the other prime), then M norm c^A>=1, V norm<=t c^A, U norm c^(r A). The max of numerator and denominator norms increases from max child norm by at most
    2(t+1)c^((r+1)A) <= 4^t c^(2r A).
For unselected rows and individual marks the prior coefficient estimates apply. Therefore for five C=max norms satisfies log_5 C<= W0+2(H+K')log_5 2; for binary log_2 C<=2H0+2X log_2 5+2K'. Here H0,W0 exclude actual selected repetitions (not merely the representative words). On five b=5,l=2 all word multipliers have a positive fixed power of 2, also after substituting l^q b^r, so M-1 is a unit mod2 and recursive Q(Z)≡1. All periods allowed.
On binary b=2,l=3, every row of the nonbase forest has h+w odd by isolation of 3, so actual m_i≡-1 mod3. At substitution Z_i=3^q_i 2^r_i for own word exponents, if any q_i>0 in a block then M≡0 mod3. Otherwise q_i=0 for all word variables and all word multipliers are unchanged, so M≡(-1)^t mod3. Thus for ODD period, M-1 is a unit mod3 in all cases. Even period with some q_i>0 also unit, but not guaranteed by pigeonhole; no unconditional all-even-period extension asserted. Recursive denominators are products of such factors, hence nonzero mod3 for all odd periods. Formula (2) gives, with T=(4 max(1,K'))^K' or weighted grouping,
    e <=2T[ W0+2(Y-6+K')log_5 2 +log_5 626+7T+5 ],       (6)
    a <=2T[ 2H0+2X log_2 5+2K'+log_2 3+7T+5 ]           (7)
for five arbitrary periods and binary odd periods respectively. This is effective and applies to arbitrary unselected topology. Pure modal run direct representation (3) remains sharper. For even-period binary blocks whose q_i all vanish, the denominator protection genuinely fails in this representation; no cancellation is assumed.

## 6. Limits and sources
No proof that K or K' is bounded independently of X,E, nor that unselected own mass is sublinear, nor that X=o(E). No absolute numeric X,a,e bound. Indeed the earlier unrestricted-template results cap X conditional on bounded full-template complexity; this report primarily improves exponent-vs-residual estimates and removes ancestor restrictions using source equality, including growing K and repeated equal weights. The earlier Grieve-Wang theorem controls full smooth residual for fixed K even if X is comparable to E; (3) does not replace that. Finite check.py tests arithmetic mechanisms, not actual H2 witnesses or machine-checked proofs.

- Previous auxiliary-packet dispersion https://github.com/miracleyacchi-lab/open-math-research/tree/1e4fc7a82a7aedbcb40cbb3e59e347a3ec19eec6/Erdos1052/Reports/auxiliary-packet-dispersion-20261216
- Previous signed simultaneous-root norm (local simultaneous_root_norm/PROOF.md; see ledger). This uses divisor-root norm and scalar protection, unlike source replacement here.
- Source fixed components and transfer identities https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Earlier moving-gcd repeated blocks https://github.com/miracleyacchi-lab/open-math-research/tree/86ed3d9fee9c538d4bb783f3dfa83a203b3ed78b/Erdos1052/Reports/moving-gcd-dispersion-20261216
- Official assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
