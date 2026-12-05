# Uniform local primitive-index cap from Laurent resultants (2026-12-05 JST)

M: mathematical proof; C: actual finite exact regressions; O: original H2 and #1052 open. Start ledger 47c4c2187a25a6df89bb0551d4124441d536ce5e. The preceding weighted-order-mass result was already committed and appended before resuming; local vector and primary/independent result files were located, their previous replay outputs match. No new count for those old certificates. Reviewed its PROOF.md (blob 40167e39d04a8bb566282aba2f7e6ede34807ba8), primitive-radical-gap (4906d85ae690b04065583c1f0ab724b15a286e5e), root-local-compression (88db7f1880fd54eb226ae47c7362873f0e078f43), order-weighted-resultants (ec1ba0621e47cc7e2025e37e3ac6c28997d017fa), primitive-laurent-factor (f1da7f7db5d8ec70f20d856ed6cca2c715c2746e), all-denominator (4f0706691136d127803369f30c41ebb5d5aca3ab) and relevant ledger entries. Exact H2 unchanged. Targeted continuity review, not archival-wide reproof or literature-priority claim. New step is to combine the existing Laurent norm with the actual primitive index and its Euler-totient degree, approximating only distinct positive levels independently within each tree. No radical cardinality cap needed.

## 1. Exact setting and main theorem

Assume E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
a,e>=1, ordinary distinct primes outside 2,5. Every ordinary prime has one incoming supplier; children strictly smaller. Thus each actual source factor has disjoint complete ordinary descendant trees. Write h_v=v2(p_v+1)>=1,w_v=v5(p_v+1)>=0, F(S)=prod_S(1+1/p)<2.

For five-source e=b*u, b=2^v2(e), u odd, fix ANY d|u, n=b*d, D=b phi(d)=phi(2n), A=Phi_(2d)(5^b)=Phi_(2n)(5). Let S be the complete ordinary descendants of A. Define c=v2(A)+sum_S h, N=|S|<=c, w=sum_S w. For each root tree T_i let k_i be the number of DISTINCT positive w values in it (0 if none), k=max_i k_i. Define t=ceil(n/D).

NEW, for every such actual primitive packet, all parities and no restriction on other packets' charges or on omega(d):

   n < (4 t c)^(k+1),                                         (1)
   n < (16(c+1))^(2(k+1)) <= (16(c+1))^(2(c+1)).                (2)

In addition,
   n < [12 c sqrt(1+2(k+1)log_2(16(c+1)))]^(k+1)               (3)
using (1) and (2). At fixed k this is O_k(c^(k+1) (log(c+2))^((k+1)/2)); the first estimate is usually better, using the actual totient ratio. In particular log n=O(c log(c+1)) uniformly. The previous primitive-radical-gap section 5 capped n with both c and omega(d) bounded; the new estimate removes the latter assumption entirely. It need not improve older special-case bounds on a prime-power or full source.

## 2. Ordinary root mass

By Mobius normalization, A/5^D>=prod_(j>=1)(1-5^-j)>=3/4, since every inverse (1+5^-j)^-1 >= 1-5^-j, and finite products of (1-x) are at least 1-sum x. The product bound is valid for any number of divisor factors. Also v2(A)<=1 (v2(5^e+1)=1), A coprime 5, A>=3*5^D/4>2. Thus there is an ordinary root, c>=1, and the ordinary root product R=A/2^v2(A) satisfies
   log_5 R>D-1.
For D>=2 this is >D/2>=n/(2t). If D=1 then n=1, and every claimed cap is immediate. Actual prime roots are distinct and each divides 5^n+1 (indeed exact order 2n by unique supply). Cancellation gives A F(S)=2^c 5^w. As F<2 and c>=1, 5^w<A<=5^n+1, so w<=n (the subsequent argument does not need the sum bound).

## 3. Laurent inequality with elementary nonvanishing and exact 5-factor removal

This is the inherited fractional-Laurent mechanism, rederived here to make the five-source local theorem self-contained. For a complete ordinary root tree T_i with p|5^n+1, choose any integer q>=1 and any nonnegative marks j_v. Let J=sum j, H=sum h, N_i=|T_i|. Define Laurent recursion
   f_v(Z)=2^h_v 5^w_v Z^(-j_v) prod_child f_child(Z)-1,
   P(Z)=Z^J f_root(Z), T(Z)=Z^q+5^n.
P integral, P(1)=p, P mod2=Z^J, by even multipliers. The determinant R0=Res(T,P) is a nonzero odd integer: modulo2, T=Z^q+1, and Z is invertible in F2[Z]/(T). Multiplication by P is invertible there. Since T(1) and P(1) vanish modulo p, multiplication by P in the quotient modulo p is not invertible (evaluation at 1 gives a nonzero linear functional annihilating its image). Thus p divides R0. These observations do not require prime-value irreducibility or a threshold on q.

Expand f_root into signed terms of the form +/- 2^H_I 5^W_I Z^(-J_I), where I is an ancestor-closed selected set in the tree. Uncombined terms number at most 2^N_i; H_I<=H. Put delta_v=q w_v-n j_v, Delta_I=sum_(v in I) delta_v, m=min_I Delta_I, M=max_I Delta_I. Then M-m<=sum_v |delta_v|. All complex roots of T have modulus 5^(n/q). Therefore
   |R0| <= 2^[q(H+N_i)] 5^(nJ+M)
by the product formula for the monic resultant and the triangle inequality.

The forced power of 5 in R0 can be checked entirely by integer determinant arithmetic. Use the basis 1,Z,...,Z^(q-1) in Z[Z]/(Z^q+5^n). A term of P from I has power E=J-J_I and coefficient +/-2^H_I 5^W_I. In column s, row r=(s+E) mod q, its multiplication entry is that coefficient times (-5^n)^((s+E-r)/q). In a determinant expansion term one chooses a term in each column with row permutation, so sum s=sum r. The total exponent of 5 in the term is
   sum_(columns) W_I + (n/q)sum_(columns)(J-J_I)
     = nJ+(1/q)sum_(columns)Delta_I >= nJ+m.
The right side nJ+m is an integer >=0 because J_I<=J and W_I>=0. Thus 5^(nJ+m)|R0, even when multiple terms cancel. Since p is an ordinary prime !=5 and divides the nonzero R0,
   log_5 p <= sum_v |q w_v-n j_v| + q(H+N_i)log_5 2.          (4)
All root sizes/depths/branching allowed; using distinct ordinary primes is essential for the actual cancellation and aggregate, not for the determinant inequality alone.

## 4. Independent approximations and local mass

For any integer k0>=0 take any subcollection of the actual root trees with <=k0 distinct positive w levels per tree. Put Q0=4tc. For each tree independently pigeonhole the fractional coordinates of s*w/n, for its distinct positive levels, in Q0 subdivisions of [0,1). Among Q0^k_i+1 points get 1<=q_i<=Q0^k_i and nonnegative integer j(w) such that |q_i w-nj(w)|<n/Q0. For w=0 take j=0; when k_i=0 use q_i=1. Nonnegative j follows from nonnegative q_i w/n and error <1. Use the same mark for repeated w. Equation (4), N_i<=H_i and 2 log_5 2<1 give
   log_5(prod_(selected roots)p) < n/(4t)+c Q0^k0              (5)
for a nonempty collection, since total occurrences <=c and total H_i<=c. Empty collection mass is zero and harmless. This is an actual mass inequality, not an assumption about complexity or a common q.

Take k0=k all roots. If n>=4tc Q0^k, the RHS <=n/(2t), contradicting section 2. This proves (1) including k=0.

The estimates also localize complexity: with Q1=8tc, the same argument gives log mass of all trees with <=k0 distinct positive w < n/(8t)+c Q1^k0. If D>=4 and n>=(8tc)^(k0+1), their mass is <n/(4t)<=D/4. Since the whole root mass>D-1>=3D/4, **more than D/2 of log_5 root mass must be in trees with >=k0+1 distinct positive w levels**. This is per actual packet, even with all other source packets uncontrolled. In particular increasing the total number of roots cannot avoid the need for locally many distinct levels when n is large relative to c.

## 5. Explicit removal of the totient ratio

Let r=omega(d); its ordered primes q_i>=2i+1 give (q_i/(q_i-1))^2<=(2i+1)/(2i-1), hence n/D<=sqrt(2r+1), r<=log_3 n. Therefore t<=3 sqrt(1+log_2 n). From (1), with l=k+1<=c+1, L=log_2 n,
   2^(L/l)<12c sqrt(1+L).
Set L0=2l log_2(16(c+1)). For c+1>=2, log_2(16(c+1))<=3(c+1); hence 1+L0<=9(c+1)^2. At L0, left side (16(c+1))^2 >36c(c+1)>=12c sqrt(1+L0). The ratio 2^(L/l)/sqrt(1+L) is strictly increasing for L>=L0, by its log derivative ln2/l-1/(2(1+L))>0. Thus L<L0, proving (2). Substitute L<L0 in the preceding inequality to obtain (3). No analytic number theory input.

Consequences: in ANY host solution, a five-source primitive packet with c<=C has index n<(16(C+1))^(2(C+1)). Its factors and ordinary closure are intrinsic, hence the set of such indices across ALL host solutions is finite and effectively enumerable by exact factorization. No assertion that cross-solution descendants are disjoint. For the top d=u, c_top alone bounds e, irrespective of other packet transfers. Along any sequence e->infinity, c_top=Omega(log e/loglog e). More generally every individual primitive n->infinity forces the same local charge growth, not merely one component selected by a maximum. The older all-packet ancestral-cut and whole-source e<=X2^Y estimates still apply; they can be stronger in their special settings. We have not bounded c_top.

## 6. Binary companion using the earlier nonvanishing theorem (H2 domain only)

This paragraph depends on the previous all-denominator-20261204 theorem, not newly re-proved in full here. Under original H2 its selected nonzero Laurent resultant estimate for each ordinary binary root p outside {3,13,41} permits any denominator and marks, with a replacement q'<=q and no increase in marked errors (and degree fraction <=1). It yields log_2 p <=sum |q h_v-n j_v|+q(W_i log_2 5+log_2 I_i), with I_i at most 2^N_i for all marked vertices. Read the actual statement in all-denominator/PROOF.md. Use exact local n=ord_p(2)/2 for roots of a primitive packet; unique supply proves this is the common n=b*d for all of them, because a smaller index would make a repeated source factor. The preceding weighted-order proof gives total ordinary root log mass>D-7 (v5 source<=2). Removing at most 3,13,41 loses <11, leaving >D-18. For D>=36 the remaining mass>D/2. Put C2=1+N+3W for the complete binary packet, W its total five-charge including direct factors, and k2=max number of DISTINCT h levels per root tree (0 on empty forest). Apply exactly the independent approximation with Q0=4t C2 to those nonexceptional root trees, all vertices marked, h replacing w. Errors summed <n/(4t), sum norm cost <=C2, giving n<(4t C2)^(k2+1). For D<36 use n<=D^2<1296, from phi(q^j)^2>=q^j for odd primes and b>=1. The same elementary inversion as section 5 therefore gives
   n < max(1296,(16(C2+1))^(2(k2+1))).
For top n=a this is a local complexity cap for the original H2, but C2 contains N (which is not controlled by X) and is NOT bounded uniformly. For bounded X, a divergent top index requires N=Omega(log a/loglog a); at bounded k2 the first bound implies C2 grows at least on scale a^(1/(k2+1))/sqrt(log a). This is a consequence of the earlier nonvanishing theorem, not a new unconditional transfer bound. No binary nonvanishing claim outside its stated domain.

## 7. Verification and remaining gap

Local audit.py with exact SymPy Bareiss determinant executed twice, byte-identical verification.json and replay.json:150 synthetic forests and 150 Laurent-norm checks;99 simultaneous approximations;22 primitive factor inputs n=1..22,6 locally admitted closures;32 actual local-root resultant divisibilities;1192 cutoff comparisons. Synthetic labels may be composite; locally admitted closures are not asserted to be actual H2 solutions. Exact determinant proof is all-size; finite regressions do not prove the theorem by extrapolation. No independent implementation claimed. No local lean/lake, no new kernel acceptance. Binary companion uses previous paper theorem; not formalized or separately numerically reverified this turn. No official checker/submission, old-repository operation, role/lease/beat/note change.

Erdos Problems #1052 is listed open (https://www.erdosproblems.com/1052). Original H2 remains OPEN: no bound on c_top, C2, X or a, and bounded-X binary forests with unbounded local complexity and simultaneous unbounded transfer remain. No progress percentage increase. The advance closes the previously explicit local five-source bounded-charge/unbounded-radical gap, not the global one.
