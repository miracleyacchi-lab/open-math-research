# Signed quotient shadows: removing the base-exponent loss from individual charge budgets
2026-12-15 JST. A new all-size elementary constraint for actual odd-a H2. The fixed denominator in each true source quotient forces the normalized integer shadow into an explicit residue class. Near the old packing threshold, its residual is necessarily a signed power of the source base; the cross-base congruence and mod-3 cleanliness then exclude that possibility on EVERY five-source singleton negative cut. This eliminates the preceding factor b^n+1 from the local budget up to an absolute constant. It also gives high-cross-depth restrictions for arbitrary signed antichains and a conditional absolute cap. No unrestricted absolute X cap or Lean proof.

## 1. Setting and exact normalized shadow
Use the assigned single-five odd-a branch, e=4 mod8, X>=33, Y=floor(log_2(5^X)). Remove the fixed 3 and 313->157->79 components. All remaining ordinary prime labels p>=7 are distinct, 1 mod3, and each row p+1=m_v prod(child labels), m_v=2^h_v 5^w_v, h_v>=1,w_v>=0. Consider the complete forest of any quotient Q=(b^N+1)/(b^n+1) where b=2 or 5, N/n is an odd integer >=3. For binary n|N|a and n odd; for five n,N are odd multiples of 4 with N|e. Thus A=b^n+1, AQ=b^N+1, and these ordinary root trees are disjoint and avoid the fixed components. Full forest abundance F=prod(1+1/p)<2; smooth product D=prod m_v=QF. For any subtree T_v let D_v=prod_(u in T_v)m_u>=p_v+1>=8.

Let c be the other prime in {2,5}. Choose any nonempty antichain S (no marked vertex is ancestor of another), replacing p_v by t_v in {-1,+1}; the exterior tree recurrence remains unchanged. Let Z be product of shadow root values. Put r_minus=#{v:t_v=-1}, L(-1)=2,L(+1)=1, G=prod_S D_v/L(t_v) (positive integer >=4). Define
 alpha_v=v_b(p_v-t_v)+sum_(strict ancestors) v_b(m_u),
 beta_v=v_c(p_v-t_v)+sum_(strict ancestors) v_c(m_u),
 d=min_S alpha_v, s=min_S beta_v.
Since all original labels >=7 these are finite. The telescoping substitution proves b^d c^s | Q-Z, independently of path overlaps: every single substitution carries the ancestor multiplier products. The prior integer-envelope proof (source-integer-frontier) gives 0<|AZ-1|<=A D/G=(b^N+1)F/G. Because b^N>=8, G>=4 and F<2, the RHS <(9/16)b^N. If d>=N then b^N | AZ-1, impossible. Thus d<N and
 U=(AZ-1)/b^d is a nonzero integer,
 0<|U|<=A D/(G b^d)<(9/4)b^(N-d)/G<b^(N-d),
 A | 1+b^d U,   c^s | b^(N-d)-U.                       (1)
Here b and c distinct, so cancellation of b^d in the last congruence is legal. Stronger than a one-base absolute magnitude bound: U has simultaneous divisibility constraints at the fixed quotient denominator and the opposite base. All shadow values are nonzero odd integers, because all t are odd and m even. A row m prod x-1 has the sign of prod x when m>=2 and x integers nonzero. Hence sign Z=(-1)^r_minus, and sign(AZ-1)=sign Z (A>=2). This fixes sign U exactly. No numerical cutoff or hypothesis on branch sizes.

## 2. Small-residual rigidity (all bases, arbitrary signed antichains)
Put T=A-b^(n-1)=(b-1)b^(n-1)+1. Since b^n=-1 mod A, the inverse b^(-d) mod A is a signed b-power with exponent j in [0,n-1]. Thus U=-b^(-d) mod A has unique representative u0=epsilon*b^j in [-b^(n-1), b^(n-1)], epsilon in {-1,+1}. This interval is inside (-A/2,A/2). Every other representative has magnitude >=A-b^j>=T. Therefore
 |U|<T ==> U=epsilon*b^j (0<=j<n).                    (2)
This criterion is sharp as a uniform residue spacing bound, not a primality assumption. In this case put m=N-d-j>0 by (1). Division by b^j gives c^s|b^m-epsilon. Also A|1+epsilon*b^(d+j). For k=d+j>=0 write k=qn+r,0<=r<n; b^k == (-1)^q b^r mod A. The residue b^r is strictly below A-1, except r=0 possibility 1, so b^k==+/-1 requires r=0 and prescribed parity of q. Consequently
 epsilon=+1: d+j is an ODD multiple of n, m is an EVEN positive multiple of n;
 epsilon=-1: d+j is an EVEN multiple of n, m is an ODD positive multiple of n.
(The k=0 negative-sign case would imply Z=0, impossible anyway.)

For five b=5,c=2, n=4 mod8: epsilon=-1 gives v2(5^m+1)=1 (5^m=1 mod4 always); epsilon=+1 gives v2(5^m-1)=2+v2(m) by LTE. In particular s>=2 and odd r_minus make (2) impossible; for even r_minus, (2) implies 2^(max(0,s-2))<=m<=N. For odd binary b=2,c=5, n odd: epsilon=-1 makes m odd, so 5 does not divide 2^m+1, yielding s=0. For epsilon=+1 and s>=1 we need 4|m, then v5(2^m-1)=1+v5(m), so 5^(s-1)<=m<=N. Thus for either base, an odd number of negative marks with s>=2 (five) or s>=1 (binary) necessarily forces |U|>=T. Even sign also forces this if the displayed exponential in s exceeds N. This is a pure elementary exclusion, not a p-adic logarithmic-form estimate. 

## 3. Uniform five singleton theorem (including actual roots)
Take any singleton S={v}, t_v=-1, so U<0, d=sum_(root-to-v incl v) w_u, s=sum_(root-to-v incl v) h_u. If v is NOT a true source root then s>=2; Section 2 excludes |U|<T. If v IS a true root, the odd-sign case of (2) would give AZ=1-5^(d+j) with d+j an even multiple of n. Therefore AZ==0 mod3, and Z==0 mod3 since A=5^n+1==2 mod3 (n even). But Z=-prod_(other true roots)p is -1 mod3 because all root labels are 1 mod3. Contradiction, including empty other-root product 1. Hence EVERY five singleton minus cut satisfies
  |U| >= T = 4*5^(n-1)+1.                              (3)
For binary the same assertion holds for every minus cut with s>=1, in particular every singleton positively five-charged vertex or vertex under a positively five-charged ancestor. No claim for arbitrary uncharged binary paths.

Combining (3) with the exact integer envelope gives (both qualifying bases)
 b^d T prod_(v in S) [D_v/L(t_v)] <= A D.              (4)
This holds for all antichains qualifying in Section 2 and every five singleton minus cut. In five case A/T<5/4 (since 4(5^n+1)<5(4*5^(n-1)+1)), so for every individual vertex
 5^(sum root-to-v w) D_v < (5/2) D.                   (5)
This removes the previous factor 2*(5^n+1), and improves that bound for EVERY n, not solely the full source n=4. In binary qualifying singleton case 2^d D_v<4D, since A/T<2. These are exact multiplicative inequalities; no rounding.

Cancel strict ancestor own charge and the full marked subtree from (5):
 w_v < log_5(5/2)
       + sum_(u outside T_v AND not strict ancestor) w_u
       + log_5(2) sum_(u outside T_v) h_u.             (6)
The constant log_5(5/2)<1 replaces log_5(2*(5^n+1)). For binary qualifying singleton:
 h_v < 2 + sum_(u outside T_v AND not strict ancestor) h_u
           + log_2(5) sum_(u outside T_v) w_u.
When a five quotient forest has only one true root r, (5) gives 5^w_r<5/2 and hence w_r=0. For an arbitrary odd-minus antichain satisfying the stated minimum cross depth, (4) gives the SAME denominator saving, not once per selected vertex: b^d G <= (A/T)D. Applying independently to ALL eligible disjoint quotient groups is legitimate by unique supply; no bound on other packet sizes.

## 4. Improved path concentration and high-height cap for low-residual frontiers
In the full remaining five forest H=Y-6,W=e-X-1, suppose some root-to-vertex path of L vertices contains all five charge except K units. For its i-th vertex counting from root, off-path own charge in (6) is <=K, and its subtree contains at least L-i+1 height units. Then
 w_i < K + log_5(5/2)+(H-L+i-1)log_5 2.
Sum and add K; L<=H and log_5(5/2)>0:
 e < X+1+(H+1)K+H log_5(5/2)+H(H-1)/2 log_5 2.       (7)
In particular if K=0 this is strictly below X+1+H+H(H-1)/4. Unlike before, the additive constant per vertex is independent of the base exponent even in a localized quotient. This is not an absolute X cap.

A different conditional absolute X bound, with a specified structural hypothesis directly on the cut: use a nonempty ALL-MINUS antichain in the full remaining five source, and suppose its normalized residual satisfies |U|<501 (T at n=4). Suppose minimum cross depth s>=H-K for a fixed nonnegative integer K. Choose any marked path; its total height >=s, so all vertices outside it have at most H-s<=K height units, hence at most K vertices. Each positive charge antichain (width) in this remaining forest has size <=K+1: at most one vertex on the path. Including fixed 313->157->79 raises this by at most 1. The prior projected-marked-carry theorem (all-size, arbitrary width r) e<2(Y+1)^(r+1) therefore yields e<2(Y+1)^(K+3). For odd r_minus low residual implies s<=1, so Y<=K+7. For even r_minus, (2) yields s<=2+log_2 e, hence in both cases
 Y <= K+9+(K+3)log_2(Y+1).                            (8)
Since log_2(Y+1)<=2 sqrt(Y+1), this implies Y+1<=9(K+4)^2 (solve the quadratic in sqrt(Y+1); sqrt(K+10)<=K+4). Thus X<=Y<9(K+4)^2, an explicit absolute cap for fixed K under the LOW-RESIDUAL cut hypothesis; neither hypothesis is known universally. Much sharper exact criterion 2^(Y-K-9)<=(Y+1)^(K+3) for Y>=K+9. At K=6, Y>=76 gives contradiction: 2^61>77^9, and the ratio increases since (78/77)^9<2. For smaller K the constraint is stronger. Since X>=33 forces Y>=76, ALL such cuts with K<=6 are excluded throughout the assigned branch. No need to assume bound on e in advance; width theorem is an explicit prior dependency.

## 5. Arbitrary-size residuals: logarithmic cross-depth tradeoff (Yu dependency)
Keep the normalized residual U from (1), and set J=ln(A D/(G b^d))>=0. For s>0 the congruence in (1) shows U is a c-adic unit. The rational form b^(N-d)/U-1 is nonzero because |U|<b^(N-d). Apply Yu's p-adic logarithmic-form lemma as formulated in Lemma 3.1, formula (3.5) of Berczes-Hajdu-Luca-Pink (2023), with number field Q, l=2, bases b,U, exponents N-d,-1, D0=max(3,N-d), heights 2 and 2(1+ln|U|). For c=2,5, c/(ln c)^2<5; ln(2 exp(5))<6 and 20 sqrt(3)<35, so coefficient 19*35^6*5*6*4<10^13. This bounds the ordinary valuation of b^(N-d)-U (denominator unit), and s=0 is automatic. The cases U=+/-1 also follow directly from elementary order/LTE, or the same nonzero form lemma. Hence
 s <= 10^13 (1+ln|U|) ln(3(N-d))
   <=10^13(1+J)ln(3(N-d)).                            (9)
This holds for either source and arbitrary signed antichains, no small-residual hypothesis. In the full remaining five forest, for an all-minus cut, K=H-s>=0 is an integer; the width argument from Section 4 still holds. Hence
 Y-6-K <= 10^13(1+J)[ln 6+(K+3)ln(Y+1)].              (10)
In particular if K<=K0 and J<=J0 for fixed K0>=0,J0>=0, then by ln(Y+1)<=sqrt(Y+1) for Y>=1 and ln6<2,
 Y+1 <= [K0+7+10^13(1+J0)(K0+5)]^2.
Thus X has that same explicit absolute bound in this more general fixed-slack fixed-height-deficit class; not a universal statement. Equivalently for any actual all-minus cut with given K the required slack is at least (Y-6-K)/[10^13(ln6+(K+3)ln(Y+1))]-1. This demonstrates that large-X high-height cuts cannot indefinitely stay close to the original envelope even when the permitted residual bound is fixed but far above 501. A growing slack or height deficit remains possible. The constants are intentionally conservative; no numerical Yu estimates on actual H2 solutions performed.

## 6. Scope and sources
The genuinely new input is the discrete residual congruence modulo b^n+1, the exact sign of arbitrary antichain shadow products, and the cross-base order obstruction that forbids the whole small-residual range, not just U=0 or U=+/-1. The complete arbitrary-size five singleton result follows from the true-root mod3 protection, not simulation. Large residual cut states and dispersed cross heights remain unconstrained by (8); no universal existence of a low-residual high-depth cut established. Unrestricted absolute cap on X,a,e and H2 remain open. No Lean verification or official submission. All numerical tests auxiliary to paper proofs.
- Prior integer envelope, source-cut depth: https://github.com/miracleyacchi-lab/open-math-research/tree/3d9db8e98c1584e4911acaafb227251df21a22ab/Erdos1052/Reports/source-integer-frontier-20261215
- Width polynomial exponent bound: https://github.com/miracleyacchi-lab/open-math-research/tree/b9173bc4126155df97d209e7a6ab4d565941b3e7/Erdos1052/Reports/projected-marked-carry-20261215
- Fixed components and transfer identities: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Yu valuation estimate: A. Berczes, L. Hajdu, F. Luca, I. Pink, Additive Diophantine Equations with Binary Recurrences, S-Units and Several Factorials, Results in Mathematics 78 (2023), Lemma 3.1, (3.5), https://link.springer.com/article/10.1007/s00025-023-01871-0 (live formula checked; only Section 5 depends on this theorem).
- Assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
Reproduce: python3 check.py. See check.log for exact arithmetic controls and limitations.
