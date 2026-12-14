# Weighted odd-supply inequality for a Mersenne residual cofactor (2026-12-14 JST)

Status: new elementary paper-level lemmas with executed exact arithmetic regressions. Applications to binary-source paths inherit earlier paper-level analytic results, not independently reverified here. No official H2, R2.H1, R2.H2 or original problem closure. Ledger snapshot 2a452c3ea75c2b6c073d03fa8b83ed5a50e84cc4 reviewed, including the new integrated report and targeted keyword searches. Prior primitive-prefix/mixed-mod59 polynomial coefficients independently rederived. Credit odd-order-sibling-traps-20261213, primitive-order-quotient-20261214, fermat-mersenne-residual-20261214 and ramified-side-budget-20261214. No archive-wide independent reproof or worldwide priority claim.

## 1. Elementary product lemma (new, does not assume primality)

Let T0>=3 be odd, p_i>=3 odd integers, i=1..m, m>=1. Write p_i+1=2^h_i g_i, g_i odd positive, and reorder so h_1<=...<=h_m. Put t=T0 product p_i, k=floor(log2 t), Delta=t-2^k>0, T_j=T0 product_(i<=j)p_i, A*=max(Delta,T0).
Then
  2^h_i <= Delta+T_(i-1)                                    (1)
for every i, and, setting d=2^(m-1),
  t <= 2^(2^m-1) product_(i=1..m) g_i^(2^(m-i)) (T0 A*)^d.   (2)

Proof: 2^k>t/2>=3p_i/2>=p_i+1, so h_i<=k. All p_l with l>=i are -1 mod2^h_i, hence Delta = (-1)^(m-i+1) T_(i-1) mod2^h_i. If Delta+T_(i-1)<2^h_i, the negative sign is impossible, and the positive sign gives Delta=T_(i-1). But T_(i-1)>1 odd divides t; it would then divide 2^k, impossible. This proves (1). Thus T_i <= g_i T_(i-1)(Delta+T_(i-1)). For i=1 this is <=2g_1 T0 A*. If T_(i-1) <= C (T0 A*)^(2^(i-2)) with C>=1, that upper bound is >=Delta; the next bound is 2g_i C^2 (T0 A*)^(2^(i-1)). Iteration proves (2).

This uses no upper bound on h_i or g_i and allows repeated/composite p_i. The genuine forest application uses distinct prime labels.

## 2. Mersenne geometry and odd supply

Let y=2^r>=8, R=y-1, A=tR, K=bitlength(A), delta=A-2^(K-1). Suppose A<y delta<=2A and R^2<=3A. Then t>=R/3, t>=3 if t is odd, r<=K-1, and
  Delta=(delta+t)/y=t-2^(K-1-r), 0<Delta<3t/y.
Since y>=8, Delta<t/2, so this is exactly the Delta in section 1. Also 4t/y>=1 and max(Delta,T0)<=4T0 t/y. Substitute into (2) and take the d-th root:
  y <= 16 T0^2 t^(1-2^(1-m)) product_(i=1..m) g_i^(2^(1-i)).   (3)
The factor 16 is uniform in m. For m=1 this says y<=16 T0^2 g_1. The sharper first inequality Delta+T0>=2^h_1 also gives g_1 >= (p_1+1)/(Delta+T0)  >= y/(7T0^2) using Delta<3t/y, T0<=4 T0 t/y, T0>=1. We retain (3) in all applications. This is an elementary local result, not an existence statement for actual plateaus.

## 3. Actual binary path: inherited prerequisites and pure-side separation

Exact single-five E: n=2^a 5^e product_P p, P distinct odd ordinary primes outside 5, e>=2, (2^a+1)(5^e+1)product_P(p+1)=2^(a+1)5^e product_P p. Ordinary prime supplier is unique. A full ordinary binary-source path p_i (terminal p_l=1) starts at a true root of 2^a+1 and satisfies p_i+1=2^h_i u_i p_(i+1), u_i contains the 5-part and all other ordinary children. Define C0=(2^a+1)/p_0, C_i=C0 product_(j<i)u_j, D=C0 product_all u_j. Ordinary side children counted by labels, excluding all other true roots. No assumptions on depth/length/branch count.

INHERITED PAPER-LEVEL INPUT: For any sequence of these paths with a->infinity and D<=a^B for fixed 0<B<3, the cited prior proofs give a plateau coefficient A=C_i<=D with H consecutive valid ceiling exponents, H>>a/log a, P=ord_A(2)=a^o(1), A odd and squarefree outside 5. The prior primitive-order exception and Fermat–Mersenne scale-gap give a=b*l, b dyadic>=2, l odd prime>=7, p0=(2^a+1)/(2^b+1), C0=2^b+1=a^o(1). The elementary trap has R=2^r-1 a Mersenne PRIME ordinary off-path child, R=a^(1-o(1)) in the lower-bound sense (log R/log a>=1-o(1)), A<2^r delta<=2A, R^2<=3A. R is coprime to C0, and is a pure leaf. Inherited proof uses subpower incomplete-period theorem (Bourgain 2007 plus weighted-word certificate); this analytic proof and certificate were not independently rebuilt in this turn. The statements below about actual paths are consequences of this input.

NEW: all other pure Mersenne off-path child labels in A have product a^o(1), without a bound on the number of such labels, the number of branches, or the product of Wieferich mixed labels. To prove it write t=A/R, y=R+1. Then t<=a^(B-1+o(1)), y>=a^(1-o(1)), Delta<3t/y<=a^(B-2+o(1)). Choose fixed eta>0 with 2eta<3-B. If another pure leaf q=2^h-1 divides t and q>=a^(1-eta), set T=t/q. T contains C0>=5. Section 1 with m=1 gives q+1=2^h<=Delta+T<=a^(B-2+eta+o(1)), contradicting 2eta<3-B. Thus every such q<a^(1-eta) eventually.

For completeness the elementary lifting argument used for the remaining small pure leaves: if H>=(q+2)P+1 and q|A, put N=(2^P-1)/A. Among q consecutive exponents v=1+jP, j>=2, in the interval, ceil(2^v/A)=1+2(2^(jP)-1)/A is odd, >q, and congruent 1+2jN mod q. If q does not divide N some value is composite; contradiction. Thus q|N. For a Mersenne prime q=2^h-1, ord_q(2)=h and v_q(2^h-1)=1; LTE gives q|P. Here H>>(a/log a) and P=a^o(1), so the length requirement holds simultaneously for ALL q<a^(1-eta). Distinctness implies their product divides P. Also 5^v5(A)<=5P (if 5 divides A, LTE at ord_5(2)=4). Therefore T0=t divided by the product of all nonpure off-path child labels in t satisfies C0|T0 and T0<=C0*5^v5(A)*P=a^o(1). T0>=5. No Wieferich assumption is needed.

## 4. Main weighted supply theorem

Let m be the number of actual ordinary off-path child labels in A other than R and other pure Mersenne leaves. This counts both mixed leaves and nonleaves. If m=0, t=T0=a^o(1), contrary to t>=R/3>=a^(1-o(1)). Thus m>=1 eventually. Order these labels by h_i=v2(q_i+1), and put g_i=(q_i+1)/2^h_i=5^w_i J_i, where J_i is the product of ordinary immediate children of q_i (empty product 1). Their subtrees and ordinary supplies are disjoint.

Equation (3) with T0 above proves
  sum_(i=1..m) 2^(1-i) log2(g_i)
  >= log2 y -(1-2^(1-m))log2 t -2log2 T0 -4.               (4)
This is new even with m variable. In particular if at most M>=1 nonpure side child labels occur along the path, it gives, uniformly in the escape sequence (which necessarily has B>=2 by R^2<=3A),
  sum_i 2^(1-i) log2(5^w_i J_i)
    >= [1-(1-2^(1-M))(B-1)-o(1)] log2 a.                  (5)
No bound on total e or on their labels, and no Wieferich premise. Formula (4) is also useful when m varies; for fixed B>2 its lower bound need not be positive at large m.

## 5. Finiteness-related corollaries

(A) Let every ordinary off-path child along a binary-source path be a leaf, and let there be at most M mixed off-path leaves and total five-adic transfer into those leaves be o(log a) along a sequence (automatically true for e<=E fixed). Then no a-divergent sequence can have D<=a^B for B<B_M, where
  B_M=3 if M<=2;
  B_M=2+1/(2^(M-1)-1) if M>=3.
For M=0 use t=T0 contradiction. For M>=1, g_i=5^w_i, weighted log supply <=sum_i w_i log2 5=o(log a). The positive coefficient in (5) for B<B_M is a contradiction. In particular, for any fixed E,M and epsilon>0, among single-five solutions e<=E with this path structure and <=M mixed off-path leaves,
  a = O_(E,M,epsilon)(D^(1/B_M+epsilon)).
Proof by contradiction to unbounded ratio: it yields a->infinity with D<=a^(1/(1/B_M+epsilon)), a fixed exponent <B_M. No numerical constant is claimed because the analytic input is inherited. When M<=2, D>=a^(3-o(1)) along every divergent sequence in this class, regardless of the number of pure leaf side children and branching rows. For M>=3, B_M>2, improving the general previously inherited D^(1/2+epsilon) on this conditional class. This is not an absolute bound on a: D can grow. For fixed e<=E one may take M<=E, but the improvement is small for large E.

(B) Independently, inherit the ramified-side-budget classification when B<3 and W_side (product of base-2 Wieferich ordinary off-path labels) is a^o(1): A=R q U where q is a single large non-Mersenne off-path prime and U=a^o(1), C0|U. Use (3) directly on t=Uq with m=1, without assuming other side leaves or a bound on nonpure side count. Then
  (q+1)/2^v2(q+1) >= y/(16 U^2) >= a^(1-o(1)).
For fixed e<=E, w_q<=E, hence J_q>=a^(1-o(1)). Thus q cannot be a leaf; its ordinary IMMEDIATE child product must have this full order of logarithmic mass. It strengthens the earlier qualitative non-Mersenne side-child requirement, not an absolute bound on the number of side children.

## 6. Executed verification and limitations

Local standard-library Python check.py was actually run twice and cmp matched. Output:
{"mersenne_lift_cases":56,"prefix_congruences":45803,"product_profiles":13712,"recurrence_steps":45803,"single_factor_cases":3951,"trap_geometry":8082,"trap_product_bounds":5318,"trap_profiles":235372}
SHA256 script d4b00baaff886b7b6410556b5b6ac3956652079171dc58733f3c6b9901d1af3e; output 16d4af6ad5da215e112ec5bd4560f5fb09b4d581e1a45cf2d362e0c8f875fed6. Counts overlap; synthetic composite and prime factors test elementary identities only, no actual H2 example claimed. Earlier mod59 polynomial independently recovered by exact finite Fourier coefficient formula; no exhaustive replay of that report. No Lean/kernel/axiom check or official submission. No absolute a,e,L,K,D cap; unrestricted fixed-e, multiple nonleaf sides, unbounded mixed charge and superpolynomial D escape remain. Both e parities, including 8|e sibling, covered in applicable conditional statements. No unsupported novelty/priority claim.

Public target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and R2.H1/R2.H2 read live, both open. Original public erdosproblems.com/1052 inaccessible this turn. Maciejewski arXiv:2605.20475 abstract and certXiv:2611.00005 abstract inspected, no finiteness proof used. Other prior references: Subbarao–Warren DOI 10.4153/CMB-1966-018-4; Bourgain 2007 DOI 10.1016/j.crma.2007.01.019 inherited, not newly reverified. Prior review targeted, not exhaustive archive or other agents' nonpublic research.
