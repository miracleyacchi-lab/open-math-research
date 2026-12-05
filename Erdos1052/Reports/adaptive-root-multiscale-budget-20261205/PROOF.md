# Adaptive root-local Dirichlet scales and multiscale all-packet budgets
2026-12-05 JST. M: mathematical proof using previously established paper Laurent bounds, with five-source bound rederived; C: executed exact regressions; O: original H2 and #1052 remain open. Start ledger 3b1a97aeeeb60a2c61ee52f951c4802aa10f7d43. Read exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW, preceding local-primitive-index-cap 7e74333ce031c52135f3c7032586a89638a2a894, all-denominator 4f0706691136d127803369f30c41ebb5d5aca3ab, weighted-order-mass and earlier relevant ledger entries. Replayed previous local-primitive audit.py, output exactly matched its verification.json; prior counts are not new. Targeted archive review, not archive-wide reproof or a claim of literature priority.

## 1. Domain and main results

Exact E: (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p, a,e positive, distinct ordinary primes outside {2,5}. Unique ordinary supply gives disjoint complete descendant forests D2,D5. Let h_v=v2(p_v+1)>=1, w_v=v5(p_v+1)>=0. Write F(S)=prod_(p in S)(1+1/p)<2, X=v5(2^a+1)+sum_D2 w, Y=sum_D5 h=floor(X log2 5), and N2=|D2|. Inherited direct v5(2^a+1)<=2 (LTE, 41 and 101 both supply 3 if the direct valuation is >=3). For a five-source ordinary root tree let H=sum h; for a binary one let C=N+3W, N its vertex count, W=sum w. H and C are actual costs. No absolute bound is assumed.

For beta=5 (any E) or beta=2 (original H2, ordinary root outside {3,13,41}), denote the own-base vertex valuation by b_v (w or h). Let n=ord_p(beta)/2 for a true root p, so p divides beta^n+1, with n dividing source exponent and quotient odd. In the five case any common upper index n with p|5^n+1 also works. Choose ANY subset of its positive valuation occurrences to mark, k distinct marked values, M marked occurrences, A=sum of unmarked b_v. Define B=H+A on five side, B=C+A on binary side. NEW optimized local estimate:
  log_beta p < 3 max(B, B^(1/(k+1)) (n M)^(k/(k+1)))          (1)
when M>0; if M=0 the simpler log_beta p<B holds. In particular, for 1<=T<=n, mark all values b_v>=T, and k_T=their number of distinct values. With C_beta=H or C, respectively,
  log_beta p < 3 C_beta T^(1/(k_T+1)) n^(k_T/(k_T+1)).       (2)
For a collection with n_i<=n use the common upper n in (1),(2), even if T>n_i, since the approximation error only decreases. Arbitrarily many distinct values BELOW T and all multiplicities are allowed.

For the complete five source let k_5(T)=max_i k_T, 1<=T<=e. Main consequence:
  (e/T)^(1/(k_5(T)+1)) < 3Y+1,
  e < T (3Y+1)^(k_5(T)+1).                                 (3)
This is a threshold-local complexity cap, rather than a restriction on ALL distinct levels. At T=1 it is a direct all-source optimization of the prior local Laurent argument. In particular the exponent k+1 improves the earlier root-local-compression e<16(12X)^(2k) for fixed k>=2 in the asymptotic sense, not a claim that all older special-case constants are improved.

## 2. Laurent input and root-local optimization

For a five-source ordinary tree T rooted at p|5^n+1, for any q>=1 and marks j_v>=0, the preceding local-primitive-index-cap section 3 proves
  log5 p <= sum_v |q w_v-n j_v|+q(H+N)log5 2.                (L5)
Brief proof: Laurent recursion f_v=2^h 5^w Z^-j prod f_child-1, P=Z^J f_root, J=sum j, T_q=Z^q+5^n. P mod2=Z^J, T_q mod2=Z^q+1; resultant odd and nonzero. p divides both at evaluation 1 and divides the resultant. Uncombined Laurent terms are indexed by ancestor-closed ideals I, with exponent residual Delta_I=q sum_I w-n sum_I j. At roots of T_q complex radius 5^(n/q) yields |Res|<=2^[q(H+N)]5^(nJ+max Delta_I). In the integer multiplication determinant in Z[Z]/(T_q), the sum of row/column indices cancels in each permutation, so each summand is divisible by 5^(nJ+min Delta_I). Removing that power and using p!=5 proves (L5). This is inherited machinery, not counted as a fresh proof discovery.

For binary true roots outside {3,13,41}, use the paper main theorem in all-denominator-20261204/PROOF.md, under the original H2 assumptions. It permits replacing q by q'<=q with no increased marked errors or unmarked q*h, and gives selected nonzero Laurent resultant
  log2 p <= sum |q h_v-n j_v|+q(W log2 5+log2 I)             (L2)
as a bound in terms of the originally chosen q,j (I is the number of ideals of the marked active tree, <=2^N). This is an inherited theorem; we do not assert the unrestricted full binary resultant is always nonzero and do not re-prove its factor classification in this turn.

Take Q any positive integer. Apply the elementary box pigeonhole to the k distinct positive marked valuations, using fractional parts of s b/n for s=0,...,Q^k and k-dimensional boxes of side 1/Q. Obtain 1<=q<=Q^k, nonnegative j(b), |qb-nj(b)|<n/Q on each marked value; all unmarked j=0. Then errors over marked occurrences total <nM/Q, unmarked errors qA. On five side 2 log5 2<1 and N<=H, so norm cost <qH; on binary side log2 I<=N, log2 5<3. For M>0,
  log_beta p < nM/Q+B Q^k.
If nM<B choose Q=1, giving <2B. If nM>=B choose Q=floor((nM/B)^(1/(k+1)))>=1. Writing r=(nM/B)^(1/(k+1)), Q>=r/2 and Q^k<=r^k give <3 B r^k. This proves (1), including all multiplicities and arbitrary dimensions. For no marks choose q=1,j=0 or just telescope the actual tree: on five side log5 p<W+H, on binary log2 p<H+3W<=A+C. For (2), since unmarked values <=T-1 and M<=N<=C_beta, B<=T C_beta. Use n>=T to bound both B and B^(1/(k+1))(nM)^(k/(k+1)) by C_beta T^(1/(k+1))n^(k/(k+1)). For an upper index n' >= n_i, use n' instead of n_i in this inequality and optimize Q with n' (the real error bound is still n_i M/Q<=n'M/Q).

## 3. General grouped source factors: multiscale budgets

For beta=2 or5 let the source exponent be E_beta=b*u, b a power of two and u odd. Factor source into Phi_(2d)(beta^b), d|u. A tensor prefix cut chooses each prime exponent range 0..j_q and partitions it into 0..c_q and the singletons i>c_q. Each group is an exact factor Q=Phi_(2R)(beta^m), R odd squarefree, by the identities
 prod_(i=0..c) Phi_(2d q^i)(x)=Phi_(2d)(x^(q^c)),
 Phi_(2d q^i)(x)=Phi_(2dq)(x^(q^(i-1))) for i>=1, q not dividing d.
Here m=b times the product of q^c on prefix cells and q^(i-1) on singleton cells, and R is the product of singleton-axis primes. Groups partition all primitive factors; their complete descendant forests disjoint. More generally any partition into genuine such cyclotomic factors with R odd (not necessarily squarefree) is admitted. Set n_G=m R, D_G=m phi(R); roots divide beta^n_G+1, though their actual orders may be smaller. For group G choose ANY integer threshold 1<=T_G<=n_G, and k_G(T_G) maximum number of distinct own-base valuation levels >=T_G in any of its root trees (0 for empty). Put alpha_G=1/(k_G(T_G)+1), and define the actual multiscale score
  S_G = max_(1<=T<=n_G) [ (phi(R)/R) (n_G/T)^(1/(k_G(T)+1)) ].
The maximum is over finitely many integer thresholds and may be evaluated at valuation-change thresholds and T=1 (no global parameter cutoff needed).

On five side normalized Q/5^D>=3/4 by Mobius product and geometric series; v2(Q)<=1, Q>2. All groups have at least one ordinary root. Let H_G=sum h over its descendants. Ordinary root log5 mass L_G>D_G-1. On the other hand (2) gives
  L_G <3 H_G T_G^alpha_G n_G^(1-alpha_G).
Monotonicity in k uses n_G>=T_G. Divide, using denominator >=1:
  (phi(R)/R)(n_G/T_G)^alpha_G < 3 H_G+1.                     (4)
Taking T_G maximizing the left and summing disjoint groups gives the unconditional general budget, for EVERY such grouping,
  sum_G S_G < 3Y+number_of_groups <=4Y,                      (5)
since H_G>=1. With one group R=1,m=e, (4) is (3). With any single genuine group c_G=v2(Q)+H_G, (4) implies
  n_G < T_G [(3H_G+1) R/phi(R)]^(k_G(T_G)+1)
      <= T_G [4c_G R/phi(R)]^(k_G(T_G)+1).                  (6)
Thus previous local primitive cap at T=1 is recovered with R/phi(R) rather than its ceiling and now applies also to groups containing many primitive factors. In particular if the count of distinct levels >=n_G^eta is <=k0 for fixed eta<1, then c_G grows at least on scale (phi(R)/R) n_G^((1-eta)/(k0+1)), even if the count below threshold is unbounded. This is a necessary local bound, not uniform c_G.

On binary side under H2 use the inherited (L2) except the three fixed root labels. Normalized factor Q/2^D>=1/3 (sum of 2^-j over positive odd j<=2/3). Write c0,G=v5(Q), L_exc,G=sum log2 p over excluded roots actually belonging to G. Remaining root mass >D_G-log2 3-c0,G log2 5-L_exc,G. Equation (2) bounds it by <=3 C_G T_G^alpha_G n_G^(1-alpha_G), C_G=N_G+3W_G, W_G includes direct charge. This weak upper bound covers empty remaining root set too. Therefore summing divided inequalities and using sum c0,G<=2 and distinct root exceptions gives
  sum_G S_G < 3(N2+3X)+2 number_of_groups+16.                (7)
Indeed 25*3*13*41=39975<2^16. No root-exception cost is charged more than once. This companion depends on the prior binary paper theorem, and is not an independent nonvanishing proof.

The new feature in (5),(7) is simultaneous applicability to all tensor cuts, all independent thresholds, and the actual k_G(T) profile, not only uniform bounds on all exponents. These are unconditional necessary inequalities within their stated domains.

## 4. Multiplicative all-divisor gain and weighted complexity

For primitive partition n_d=b*d, D_d=b phi(d) (d|u). Choose T=1, any common k at least the actual local maxima, alpha=1/(k+1). By (5),
  e^alpha F_alpha(e_odd) < 3Y+tau(e_odd),
where
  F_alpha(u)=prod_(q^j||u) [ q^(-j alpha) +
       (1-1/q)(1-q^(-j alpha))/(1-q^(-alpha)) ].
This is the exact identity b^alpha sum_(d|u) phi(d)d^(alpha-1)=e^alpha F_alpha(u), from geometric sums; every factor >=1 for alpha<=1. It yields
  e < [(3Y+tau(e_odd))/F_alpha(e_odd)]^(k+1).
No uniform k assumed: use actual k. For binary with actual maximum distinct h count k_2 and alpha_2=1/(k_2+1), the identical identity and (7) give
  a^alpha_2 F_alpha_2(a_odd) < 3(N2+3X)+2tau(a_odd)+16.
These extend the earlier specific alpha=1/2 divisor-weighted budget with normalized mean/gcd hypotheses (order-weighted-resultants, section 5). Neither bound is asserted to dominate those older estimates under their different hypotheses. A single large five prime power q^j||u may also be grouped into full prefix on q-axis, leaving other axes as individual divisor factors. With u'=u/q^j, n_d=b q^j d and R interpreted as rad(d), m=bq^j d/rad(d), take common T<=bq^j and actual k across the grouped forests. Then (5) gives
  (bq^j/T)^alpha V(u') < 3Y+tau(u'),
  V(u')=sum_(d|u') phi(d)/d=prod_(r^i||u')(1+i(1-1/r)).
So q^j<(T/b)[(3Y+tau(u'))/V(u')]^(k+1), a polynomial-in-average-charge conditional bound when the high-level count is fixed, compared with earlier exponential prime-power caps. It remains valid when k is its actual growing value.

## 5. Per-root ladder of large valuations and mass localization

Take any actual root p with exact half-order n, L=log_beta p, rho=L/n>0, C_beta=H or C as in section1, beta2 exception restriction. Then (2) gives
  (n/T)^(1/(k_T+1)) < 3 C_beta/rho.
Order its distinct positive own-base valuations b_(1)>...>b_(k)>0; append b_(k+1)=0. Take T=b_(j)+1 for each j. When T<=n, k_T=j-1, giving
  b_(j)+1 > n (rho/(3 C_beta))^j, j=1,...,k+1.             (8)
If T>n the inequality is automatic, since rho<2, C_beta>=1. The end j=k+1 is a local index cap for a root carrying a fixed fraction rho of its source-index log mass. This gives a lower scale for EACH distinct level in an arbitrary root, not merely a total number of levels. With arbitrary selected distinct levels k and occurrence count M>=1, (1) also implies
  A+C_beta > (L/3) [L/(3 n M)]^k
(the branch B>nM follows since L<2n and M>=1). This is a residual self-charge necessity after marking any chosen levels.

For a collection of five roots of actual local indices <=e with at most k0 high levels >=T per tree, (2) bounds their aggregate log5 mass by 3Y T^(1/(k0+1)) e^(k0/(k0+1)); if this is o(e) then the remaining trees carry (1-o(1)) of log mass. Their self-return charge differs from log mass by at most Y log5 2, so when X=o(e) they carry (1-o(1)) of total self-return charge e-X as well. In particular with X=O((log e)^r) for any fixed r>0 and fixed eta in (0,1), set T=ceil(e^eta); (3) forces k_5(T)+1 >= Omega(log e/loglog e). There is a tree with many distinct large levels, even if all small levels are unrestricted. For beta2, analogous mass and complexity statements hold with N2+3X replacing Y and ignoring three fixed exceptions. These are necessary growth conditions, not a contradiction with the exact budgets.

## 6. Verification and limitations

Actual local Python/SymPy audit (audit.py): run twice, byte-identical JSON. 20000 exact optimized Q arithmetic profiles, 10000 multiscale threshold profiles, 2000 exact formal divisor factorization products, 68 tensor partitions and 268 integer cyclotomic group identities, 24 local grouped source-factor inputs with 5 locally admitted closures, 27 local threshold inequalities, 21 actual local-root markings and exact odd nonzero determinants divisible by their roots. Local groups can fail whole-source unique supply; none asserted to be a new H2 solution. Previous local-primitive audit rerun matched saved output and is not counted anew. Finite tests do not prove the all-size result or independently recheck binary nonvanishing theorem. The independent BigInt arithmetic replay (independent.mjs) was executed twice with identical output: 8556 optimization profiles, 83700 threshold profiles, 68 partitions and 536 group identities/normalizations (both bases), 8000 formal divisor products. An initial script-only Number/BigInt multiplication type error was corrected before the two successful runs. The primary local threshold checks were strengthened to test (3H+1) directly; both final Python runs reproduced the original verification.json. Independent coverage is optimization and group/weighted divisor arithmetic only, not a second full tree proof or independent validation of binary nonvanishing. No local Lean or Lake executable, no new kernel acceptance. Exact H2 unchanged, no official checker/submission, assignment/role/lease/beat/note or old-repository change.

Open status: original #1052 search listing https://www.erdosproblems.com/1052 still OPEN (direct site access blocked). Neither X, N2, actual max high-level count, nor a has a universal bound here. In particular bounded X with growing binary root complexity is not excluded, nor the unbounded-X regime with many high levels in both sources. Next goal is to use the large-level ladder and actual multiplicative-order constraints to obtain a contradictory upper restriction, rather than assume any of the missing bounds. No progress-percentage increase.
