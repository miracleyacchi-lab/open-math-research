# Integer-root coefficient obstruction and exact source-polynomial identity
2026-12-16 JST. Continuation of effective-source-replacement-20261216. All-size, arbitrary even and odd repeated words: a zero/nonzero POLYNOMIAL dichotomy, with exponent inequality in the nonzero case independent of denominator residues. The exact identity case has quantitative own-mass, visible reduced denominator and cyclotomic packet constraints. In particular a composite primitive binary packet with only pure dyadic selected repeated words has NO identity exception. Not an absolute X bound or Lean/official verification.

## 1. Setting and representation
Assigned odd-a single-five H2, e=4 mod8. Remove ordinary root 3 and the five base 313->157->79. Binary remaining source product is (2^a+1)/3, all ordinary labels distinct outside 2,5,313 and 1 mod3. Row p+1=2^h5^w prod(children). H2=a-Y-2,W2=X, Y=floor(X log_2 5). Use the representation from effective-source-replacement: disjoint selected individual rows (partial own heights allowed) and selected contiguous repetitions of words of t_j>=1 multipliers m_{j,k}, r_j>=1 repeats. No condition on period parity. Unselected topology arbitrary. H0 is unselected own height. K'=individual mark count + sum(t_j+1). Each selected row height, each period own height, and each total repeat own height gets its own variable 2^u (shared variables for equal exponents allowed). The period M=prod m_k, V=sum suffix products, U=M^r are represented symbolically, with actual cross powers as coefficients. At a repeated block, use
  P'=U(M-1)P_c - V(U-1)Q_c, Q'=(M-1)Q_c.
At base rows use P'=multiplier prod child P - prod child Q, Q'=prod child Q, and product over root trees. P,Q integer polys, actual P/Q=(2^a+1)/3. All coordinate degrees bounded by occurrence counts d_i, sum d_i u_i<=2a. The recursive norm bound (both P,Q) is
  log_2 C<=2H0+2X log_2 5+2K', C=max(1,||P||_1,||Q||_1).
The bound holds with grouping identical variables; K' inside the coefficient bound remains the raw variable count.

## 2. Weighted approximation and a nonzero polynomial bound
Allow any integer resolution A>=4. With m distinct variables and degree/occurrence bounds d_i, set L_i=A max(1,m)d_i and T=prod L_i (empty T=1). Pigeonhole fractional parts as in previous report gives positive t<=T, q_i>=0 integer, |t u_i/a-q_i|<1/L_i. In particular sum d_i|t u_i/a-q_i|<1/A if m>0, and sum d_i q_i<=2t. With g=floor(a/t), s=a-tg, r_i=u_i-g q_i, D=sum d_i max(-r_i,0), R+=sum d_i max(r_i,0),
  D+R+ <= (g+1)/A+2t.
Define Z_i(v)=2^r_i v^q_i, and integer polynomial
  J(v)=2^D [3P(Z(v)) -(2^s v^t+1)Q(Z(v))].
All denominators cleared by D. Since Z_i(2^g)=2^u_i, J(2^g)=0. The NEW point: if J is not the zero polynomial, its least nonzero coefficient (after factoring a power of v) is divisible by 2^g, because evaluation at the nonzero integer 2^g vanishes. Hence 2^g<=||J||_1. No residue restriction on Q or M-1. Also
  ||J||_1 <= C(3+2) 2^(D+R+ +s)
           <=5 C 2^((g+1)/4+3t).
Thus (3/4)g<=log_2(3C)+2+1/4+3t (rounded), and a<t(g+1) gives the safe bound
  a <= 2T[ log_2(3C)+3T+4 ].                         (1)
Together with Section 1 this gives
  a <=2T[2H0+2X log_2 5+2K'+log_2 3+3T+4].          (2)
For A=4, T=(4 max(1,K'))^K' without grouping, independent of exponent parity of ANY selected template. In fact the abstract argument holds for any source b^E+1 and G P=(b^E+1)Q, exponents summing <=B E for B=1 or2, with b^g root and bound E<=2T[log_b(GC)+(B+1)T+4], b>=2. No nonzero-mod-l test needed for J nonzero, no use of external transcendence.

The alternative is genuine polynomial IDENTITY J=0. Then define actual root rational functions f_p(v)=P_p(Z(v))/Q_p(Z(v)). Every Q_p(Z(v)) nonzero polynomial (actual at 2^g positive), and
  3 prod_p f_p(v)=2^s v^t+1.                         (ID)
We do not infer that (ID) is impossible in general.

## 3. Exact growth degree: identity forces near-total own-height selection
Call a row active if its selected individual q_i>0; call a selected repeat block active if total-repeat variable q_U>0. When q_U=0, all its word variables have q_i=0: total repeat height >= each period own height, and nearest approximations have error <1/A<=1/4, so no period q_i can be positive. Constants in rows with q=0 therefore equal actual multipliers; in a q_U=0 block the entire actual affine map remains unchanged.

As v tends to positive infinity, each root function is asymptotic to c_p v^n_p with c_p>0, n_p a nonnegative integer. A subtree with no active row/block is its actual constant prime. Proof by induction: base row with at least one active input or positive q has positive leading coefficient and degree sum of child degrees plus its own q (or 0 when unselected). Otherwise it equals the actual constant. For a block, for sufficiently large v all word multipliers >=2, so alpha(v)=V/(M-1) lies in (0,1] and has finite limit since rational and bounded. The top is U(v)(f_c(v)-alpha(v))+alpha(v). If f_c grows then its degree adds q_U; if f_c constant actual prime>=3 and q_U>0, leading coefficient positive because alpha limit <=1. If neither active it remains actual. Thus n_p is sum of q values of active individual rows and active TOTAL repeat variables in tree p, excluding representative period variables.

Under (ID), sum_p n_p=t. Effective selected own mass U_eff (sum marked height portions plus total block heights, not representative word heights) is a-Y-2-H0. Summing approximation errors for those occurrences gives strictly
  (t/a)(Y+2+H0) = t -(t/a)U_eff < 1/A,
hence
  Y+2+H0 < a/(A t).                                  (3)
If no active selection (ID) already impossible. In particular identity can only arise if cross transfer and unselected own height are a small fraction of a. This exact degree argument is independent of residue protection. If a <= A(Y+2+H0), identity impossible and (2) holds.

## 4. Visible dormant words and inactive-root coverage
Call an active block dormant-word if all q_i of its representative word vanish. At v=0, active individual row assigns output -1 and erases all descendants. Active block assigns alpha(0): if some word q_i>0 then M(0)=0 and alpha(0)=-V(0) is dyadic rational; otherwise it is actual rational alpha=V/(M-1), in reduced form U_j/G_j with G_j=(M-1)/gcd(V,M-1) odd. Active block also erases bottom subtree (U(0)=0). For inactive blocks, q_U=q_word=0, the actual repeated affine map has INTEGER coefficients, so brings no new denominator at zero. Every inactive base row uses integer multiplier. Hence only those dormant-word active blocks not below another active individual row or active repeat contribute to possible odd denominator at v=0. Call them visible; they are pairwise incomparable. All rational values at zero well-defined because Q(0)=prod (M(0)-1) nonzero (M(0)=0 or actual M>=2).

Let R0 product of true roots with no active row/block in their trees (inactive roots); these factors are actual CONSTANT primes and no visible block belongs to them. Under (ID) at v=0, 3R0 times product of active root zero-values equals 1. Each odd denominator in active root values divides product of the reduced denominators of visible dormant-word blocks, by the recursion. Therefore
  3 R0 | prod_visible G_j.                           (4)
This is stronger than mere divisibility of Q(0); neither inactive trees nor erased blocks can pay denominators. In particular at least one visible block period is even with 3|G_j, so 9|M_j-1 (all actual m_i=-1 mod3 imply V divisible3 in even period).

For a visible block write H_j,W_j for its representative word's total own and cross charges, k_j for actual repeat count. Since each word q_i=0, the sum of t H_j/a over all visible words <1/A by the weighted approximation budget (count each occurrence). Also total block exponent k_j H_j and q_U>=1 have approximation error <1/A, giving
  k_j > A q_U-1,  hence k_j>=A q_U>=A.
Indeed t H_j/a<1/A while t k_j H_j/a>q_U-1/A. Therefore sum visible W_j<=X/A (these actual blocks disjoint). Since G_j<=M_j-1,
  log_2(3R0) < a/(At) + (X/A) log_2 5.               (5)
In particular log_2(3R0)<2a/A, using X log_2 5< a in this stratum. Exact identity cannot carry appreciable source root mass in inactive trees except O(1/A) proportion, arbitrary selectable resolution. If all visible words pure, then an inactive true root p with half-order d must divide some 2^H_j-1, so 2d|H_j<a/(At). Thus ALL true roots in packets with d>=a/(2At) must be active. More generally if X<A, visible words are automatically pure by their k_j>=A.

## 5. Cyclotomic factor transfer of the identity
A stronger condition uses polynomial factors of (ID), not only evaluation at zero. Let g0=gcd(a,t)=gcd(s,t), an ODD integer; t0=t/g0,s0=s/g0, gcd(s0,t0)=1. Then
  2^s v^t+1 = prod_(d|g0) F_d(v),
  F_d(v)=Phi_(2d)(2^s0 v^t0).
Each F_d is primitive integer polynomial (constant 1) and irreducible over Q up to scalar. Proof: for a root z, xi=2^s0 z^t0 is primitive order 2d. The field Q(xi) has integral normalized 2-adic valuation, since xi is minus an odd-order root of unity and such roots lift via Hensel from the residue field of finite unramified extensions. The monic polynomial T^t0-xi 2^(-s0) over Q(xi) is irreducible: every root has valuation -s0/t0, so a monic factor degree m has constant valuation -m s0/t0 integral, implying t0|m. Includes s0=0,t0=1. Since Q(z) contains xi, [Q(z):Q]=t0 phi(2d), the degree of F_d. Thus irreducible (same local argument as auxiliary-packet-dispersion).
Under (ID), multiply denominators. Each F_d divides at least one TRUE-ROOT numerator P_{p_d}(Z(v)) over Q, since F_d nonconstant irreducible. Clear dyadic denominators of that polynomial by multiplying a power of 2; Gauss lemma for primitive F_d implies integer polynomial divisibility. Evaluate at v=2^g. Then F_d(2^g)=Phi_(2d)(2^(a/g0)), odd, and
  F_d(2^g) | p_d prod_(blocks in tree p_d)(M_j-1).     (6)
The product includes ALL selected repeated blocks in THAT tree. This is independent of whether their q_word vanishes. In particular for any actual root l in that cyclotomic group other than p_d (including base 3 for d=1) there must be a selected period in tree p_d with l|M_j-1. The group factors are squarefree by actual ordinary supply. If a,t coprime there is one group, hence ONE tree must supply all other true-root primes through these period denominators.

For d=g0, every true root l of the original primitive packet Phi_(2a)(2) is included in F_g0(2^g): ord_l(2)=2a so ord_l(2^(a/g0))=2g0, and l cannot divide 2g0. If ALL selected repeated words are pure dyadic, then M_j=2^H_j, H_j<=a-Y-2<2a, so NO primitive-packet prime can divide M_j-1. Thus (6) forces the entire primitive packet to have at most one true root. We obtain the unconditional effective bound (2) for arbitrary even or odd pure-dyadic selected repeated words whenever Phi_(2a)(2) is composite (squarefree, at least two roots). More generally (2) holds if at least two primitive-packet primes fail to divide the product of all selected M_j-1, regardless of word charges. No hypothesis of small X or fixed K'. This is a stronger effective exclusion than the previous odd-period-only bound, not a proof that the primitive packet is always composite.

## 6. Explicit transfer cost for mixed-period identity
Let L be all primitive-packet true roots l|Phi_(2a)(2), and define n_l=ord_l(5), lambda_l=n_l/gcd(n_l,2a). Under (ID) choose p_*=p_(g0) from (6). Every l in L except possibly p_* is assigned to at least one selected word in that ONE tree with l|(2^H_j 5^W_j-1). Such a word is necessarily mixed (W_j>0), since pure words cannot have 2a|H_j. Raising the congruence to 2a, or using equality of the orders of 5^W and 2^H, gives
  lambda_l | W_j,
  n_l/gcd(n_l,W_j) = 2a/gcd(2a,H_j).                    (7)
Thus if B_j is the set assigned to period j, w_j^*=lcm_(l in B_j) lambda_l divides W_j. The sets can be made a disjoint partition of L minus p_* (if p_* outside L, all L). Actual repeated blocks are disjoint, repetitions r_j>=1:
  X >= sum_(nonempty B_j) r_j W_j >= sum_j w_j^*.      (8)
In particular if at least two primitive roots have lambda_l>X then (ID) impossible. More generally define the finite relaxation C(L)=min over deleting one l from L and all partitions of remaining L of sum over parts of lcm of their lambda_l, with empty partition cost 0. Then identity requires X>=C(L); (2) holds whenever X<C(L). This is a transfer lower bound in the exceptional case, not an upper bound on X. The exact paired order condition in (7) can only increase the packing cost when period heights and repeat lengths also constrained. For an unbounded primitive packet no claim that C(L) must be large, since all lambda_l could in principle be small.

## 7. Scope and sources
The polynomial identity branch has not been excluded for prime primitive packets, arbitrary mixed repeated words or unbounded complexity. Equations (3)-(6) are necessary constraints only. No absolute bound on X or a,e, no Lean verification or official H2 closure. Finite tests are arithmetic regressions, not actual solution witnesses.
- Predecessor effective-source-replacement https://github.com/miracleyacchi-lab/open-math-research/tree/cea042ab79155bdd5c9d49bb05fa7645d31654c9/Erdos1052/Reports/effective-source-replacement-20261216
- Cyclotomic local irreducibility argument https://github.com/miracleyacchi-lab/open-math-research/tree/1e4fc7a82a7aedbcb40cbb3e59e347a3ec19eec6/Erdos1052/Reports/auxiliary-packet-dispersion-20261216
- Fixed components and transfer identities https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
