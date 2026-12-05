# Protected-core ancestral and label cuts; distributed high-level complexity
2026-12-05 JST. M: paper proof; C: exact finite regressions; O: H2 and Erdős #1052 open. Start ledger 120d52621ccf86379510282c8a7df4d7eef8c54e. Read LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW. Compared primitive-radical-gap (4906d85ae690b04065583c1f0ab724b15a286e5e), all-packet-cut (8e71dfa9761034007194d8840ad2e8779306d883), adaptive-root-multiscale-budget (4c9161d9f7cfdef35bebdf228bb28c62a6b0d7ad), weighted-order-mass (40167e39d04a8bb566282aba2f7e6ede34807ba8), and relevant earlier ledger entries. Targeted prior-proof review, not archive-wide reproof or literature-priority claim. Exact target H2 unchanged.

## 1. Setting and new theorem

Assume exact E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
a,e>=1, distinct ordinary primes outside {2,5}. Ordinary valuation one gives disjoint complete ordinary source forests; children are strictly smaller than parents. For beta=2 or5 let gamma be the other base; n_host=a or e. Take ANY m>=1, odd squarefree R>1 with mR dividing n_host and n_host/(mR) odd. Define A=Phi_(2R)(beta^m), D=m phi(R). This is a genuine source factor, not necessarily an individual primitive factor at the original base. Its complete ordinary forest is S. For each vertex let h_p=v_beta(p+1) (own charge), w_p=v_gamma(p+1) (cross charge), H=sum_S h_p, c=v_gamma(A)+sum_S w_p. F(B)=prod_(p in B)(1+1/p); F(P)<2.

Choose ANY proper divisor R0|R. Let r be the least prime divisor of R/R0, M=mr, D0=m phi(R0), eps=mu(R/R0), A0=Phi_(2R0)(beta^m). Since A and A0 occur in the distinct factors of beta^(mR)+1, their ordinary roots and all descendants are disjoint in the actual E. This protection does not require A0 to be a primitive factor at the original base.

For any T>=1 let U be EITHER the set of vertices with p+1>=beta^T, OR the ancestor closure (including the vertices themselves) of all h_p>=T. Both U are ancestor closed and all their labels satisfy p+1>=beta^T. Put B=S\U, H_B=sum_B h_p, c_U=v_gamma(A)+sum_U w_p, J_U=product of ordinary roots of B (frontier below U), C=gamma^c_U J_U. Set L=min(T,M).

**Five-source theorem (all parities, no extra restrictions):**
  5^L < 2(4c+3) 5^D0 C,                                     (1)
  L < D0+c+2+H_B.                                            (2)
In particular on choosing the label cut,
  sum_(p in S, p+1<5^T) v5(p+1) >= min(T,mr)-D0-c-1.         (3)
On choosing the own-charge cut, H_B<=sum_(0<h_p<T) h_p. With nu_w the multiplicity of positive own charge w,
  mr < (D0+c+2) prod_(0<w<mr, nu_w>0)(1+nu_w).                (4)
Thus only the sites strictly below mr are needed to pay the radical gap. In particular their count K_low satisfies 2^K_low > mr/(D0+c+2). There is no bound on radical size, multiplicities in the original exponent, or other packets' charges.

**Binary-source theorem (all exact E):** whenever A0 contains an ordinary prime, OR eps=-1,
  2^L < 324(L+1)^2 2^D0 C,                                   (5)
  L < D0+3c+9+2 ceil(log2(L+1))+H_B.                          (6)
In the label-cut form this bounds the actual low-label dyadic charge, and the own-charge cut bounds the low-height dyadic charge. The only unprotected case in exact E is m=2,R0=1,eps=+1; no claim of (5) or (6) is made there.

These results combine the earlier protected rational denominator argument for primitive radical gaps and the ancestral real cut. New parts are their simultaneous application, label-cut formulation, restriction to low sites in (4), and use of *grouped* comparison factors, so omitted primes may have arbitrary multiplicity in the original exponent. Earlier primitive-radical-gap removed primes of exponent exactly one to preserve the primitive packet model. Here both factors are genuine divisors of the same subsource even when the comparison is a product of multiple original packets. No assertion of superiority over all earlier quotient-specific bounds.

## 2. Proof: protected normalized factor

For x=beta^-m the usual Mobius formula gives
  f=A/beta^D=prod_(v|R)(1+x^v)^mu(R/v),
  g=(A0/beta^D0)^eps,
and f/g is the product of the remaining factors with v not dividing R0. Such v are odd and >=r. The sum of their x^v is bounded by s=x^r/(1-x^2). For any finite signed product of (1+y), if sum y=s<1 then both it and its reciprocal lie in [1-s,1/(1-s)], by multiplication of (1-y) bounds. Thus |f/g-1|<=s/(1-s)<2 beta^-M. The total sum over odd v>=1 is <=x/(1-x^2). It follows that f,g are in [3/4,4/3] for beta5, and in [1/3,3] for beta2. Consequently |f-g|<3*5^-M for beta5 and <6*2^-M for beta2.

For beta5, A0 is coprime to 5 and v2(A0)<=1 because it divides 5^(mR)+1 (always v2=1). Its degree D0>=1, so A0>=3*5^D0/4>2. Hence it contains an ordinary prime. For beta2, A0 is odd >1. If it has no ordinary prime, it is a positive power of 5. If eps=-1, g has a nontrivial factor 5 in its reduced denominator; the comparison below still works. If eps=+1, protection might fail. The exact E direct v5(2^a+1)<=2 follows from ord_125(2)=100, 2^50=-1 mod125, and 41 and 101 dividing 2^50+1 with both successors supplying 3. Thus A0<=25 in the pure-five case, and D0<=6 by f0>=1/3. Enumerate odd squarefree R0 with phi(R0)<=6: 1,3,5,7. The possibilities m phi(R0)<=6 give A0=3,5,9,17,33,65 for R0=1; 3,13,57 for R0=3; 11 for R0=5; 43 for R0=7. Only A0=5 at m=2,R0=1 is pure-five. No general upper bound on H or c is used.

## 3. Proof: exact cancellation on an ancestor-closed cut

For ANY ancestor-closed U, B=S\U is downward closed. Let J_U be the product of roots of B, including unmarked source roots. By unique ordinary supply, cancellation gives exactly
  A F(U)=C beta^(H-H_B),
  C=gamma^c_U J_U=gamma^c beta^H_B/F(B)<=gamma^c beta^H_B.
The frontier product is an integer with ordinary factors exclusively from S. In particular C is coprime to beta. Put V=f F(U)=C beta^(H-H_B-D). Its reduced denominator is a power of beta. When A0 has an ordinary prime p0, that prime is absent from S; if eps=+1 it divides the reduced numerator of g, and if eps=-1 it divides its reduced denominator. Neither can occur for V. If A0 is a pure power of gamma and eps=-1, g has a gamma-factor in its reduced denominator. Again V cannot equal g. Thus V!=g in precisely the protected cases asserted above. This is the essential new comparison, not an assumption of cross-solution supply uniqueness.

Since V>=f, its reduced denominator is <=(4/3)C for beta5 or <=3C for beta2. The reduced denominator of g is <=(4/3)5^D0 or <=3*2^D0, respectively. Cross multiplication gives
  |V-g| >= 1/(2 C 5^D0)  (beta5),
  |V-g| >= 1/(9 C 2^D0)  (beta2).

On five side every ordinary vertex has cross dyadic charge >=1, so |S|<=c and c>=1. For either cut U all p+1>=5^T. Since F(U)<2, telescoping gives
  F(U)-1<=2 sum_U 1/p <= 2c/(5^T-1) <= (5/2)c 5^-T.
With the omission bound and f<=4/3,
  |V-g| < (4c+3)5^-L.
Combine with the protected denominator to prove (1). Use C<=2^c 5^H_B and 2(4c+3)2^c<5^(c+2) for every integer c>=1 (base c=1, ratio 5/2 exceeds growth of 4c+3). Then (2) holds. Integer rounding gives (3).

For (4), set B0=D0+c+2. From (2) for the own-charge cut,
  min(T,M)<B0+sum_(0<h_p<T)h_p.
Use T=M. If M<B0 the claim is immediate. Otherwise list positive levels u_i<M in increasing order, with cumulative sums S_i=sum_(j<=i)nu_(u_j)u_j. Let i be the first index for which M<B0+S_i (exists by T=M). For every j<=i, T=u_j gives u_j<B0+S_(j-1), so B0+S_j<=(1+nu_(u_j))(B0+S_(j-1)). Multiply and enlarge to all levels below M. This proves (4), then product <=2^K_low gives the count inequality. High levels >=M cannot pay this particular radical gap.

On binary side there is no bound on |S| from c. Use a uniform tail estimate instead, proved here from the inherited path partition. Partition the finite forest into upward paths selecting one child at each nonleaf. Each path starts at a distinct true leaf ell=2^h5^w-1 (h>=1,w>=0); along a path the next label is >=2p-1. The sum of reciprocals of path labels from first label p onward is <=2/(p-1). For any integer t>=2, a path with leaf ell+1<2^t contributes at most 4*2^-t from labels >=2^t-1; there are at most t(t+1) such leaves by distinct smooth pairs. For a high leaf ell+1>=2^t its full path reciprocal sum <=4/(ell+1). Sum over all pairs: for 1<=h<=t the geometric tail in w is <=(5/4)2^-t per h; for h>t both geometric sums total (5/4)2^-t. Thus sum_{p in S,p+1>=2^t}1/p <=(4t+5)(t+1)2^-t. Telescoping abundance with F(S)<2 yields
  F({p in S:p+1>=2^t})-1<10(t+1)^2 2^-t.
For t=1 the same inequality is immediate from F<2. Since U is contained in this high-label set at t=L, combine with |f-g|<6*2^-M and f<=3:
  |V-g|<36(L+1)^2 2^-L.
The protected lower gap gives (5). Use C<=5^c 2^H_B, 5<8, and 324<2^9 to obtain (6). This proves the binary inequality without any leaf, depth, or vertex-count cutoff.

## 4. Applications to actual orders and repeated exponent primes

For the original primitive factor at index n=b*d (b dyadic,d odd), put R=rad(d), m=b*d/R, so A=Phi_(2d)(beta^b)=Phi_(2R)(beta^m). Every ordinary root p has exact ord_p(beta)=2n: a smaller half-order would place it in a distinct earlier primitive factor of the same source, contradicting valuation one. In particular p>=2n+1. This allows label-cut inequalities (3),(6) at beta^T<=2n+1 to restrict ONLY non-root labels; all true roots are in U. The frontier product itself is constrained by (1),(5), with actual high cross-charge c_U, not the total number of vertices.

For any prime q|d, remove q from R even if q has exponent j>=2 in d. Then R0=R/q, r=q, D0=m phi(R/q), M=mq. The new five inequality (4) implies
  q < [phi(R/q)+(c+2)/m] prod_(0<w<mq)(1+nu_w).
This is valid for every prime divisor of every actual primitive packet. In particular for e=b*u, q^j||u, v=u/q^j, use all distinct packets indexed by q^i d, 1<=i<=j,d|v. In each let m_id=b q^(i-1)d/rad(d), c_id its actual cross charge and K_id count of sites with 0<v5(p+1)<m_id q. Then
  product_(i,d) q/[phi(rad(d))+(c_id+2)/m_id] < 2^sum_(i,d) K_id,
  sum_(i,d) K_id <=Y,
where Y=sum_D5 v2(p+1)=floor(X log2 5) as in previous work. This follows by multiplying (4); no charge from a packet outside the q-containing collection is used. Individual factors smaller than one may be replaced by one in a weak product bound, since each K_id>=0. If m_id q<=D0+c_id+2 the corresponding bound may be vacuous. Prior quotient-pairing bounds may be stronger for certain prime-power patterns; this is a necessary budget on the restricted low sites, not a uniform cap.

For a prime-power primitive binary index with R=q, the comparison A0=2^m+1 has eps=-1 and is always protected. Then D0=m. Even at bounded transfer c, all scales T<=mq must meet (6); at T below the root-order cutoff the entire required dyadic mass lies in lower descendants. This is a local quantitative requirement and not an exclusion of arbitrary large roots or of multiray limits.

## 5. Distributed large-level counts via the previous multiscale theorem

This is an additional deduction, independent of the protected-core cut. Use the preceding adaptive-root-multiscale-budget result in the five-source domain:
for e=b*u, d|u, n_d=b*d, H_d=sum of dyadic charges in that primitive packet, and any 1<=T_d<=n_d, let k_d(T_d) be the maximum number of DISTINCT own five-valuation levels >=T_d in any one of its actual root trees. Then
  (phi(d)/d)(n_d/T_d)^(1/(k_d(T_d)+1)) < 3H_d+1.
Every five packet has H_d>=1 and sum_d H_d=Y. Put t=tau(u), k_d=k_d(T_d), and use natural logs:
  B=ln(1+3Y/t)+sum_(q^j||u) [j/(j+1)] ln(q/(q-1)).
Taking logs and summing, Jensen and the exact divisor multiplicity identity give
  sum_(d|u) ln(n_d/T_d)/(k_d+1) < t B.
Indeed q divides exactly t*j/(j+1) divisors and d/phi(d) is the product of q/(q-1) over such q. Cauchy-Schwarz now gives the new mean-complexity bound
  sum_(d|u)(k_d+1) > [sum_(d|u) sqrt(ln(n_d/T_d))]^2/(tB).
The case all log terms zero is trivial. Also sum_d k_d<=Y, because each maximum is realized in a disjoint actual tree, and each of its distinct levels requires a vertex with h_cross>=1. Thus this holds for independently chosen thresholds across ALL primitive components. At T_d=1 and e>1, sqrt(ln n_d)>=ln n_d/sqrt(ln e), while sum ln n_d=t(ln b+(ln u)/2)>=t ln e/2 by divisor pairing. Hence
  (1/t)sum_d k_d(1)+1 > ln e/(4B),
  ln e <4(1+Y/t)B.
The latter is a relative upper bound; it is not claimed to dominate every previous bound on e.

NEW quantile form (many disjoint trees, not just one): fix 0<=eta<1/2 and e^(1/2-eta)>=2. Take T=ceil(e^eta). By divisor pairing at least t/2 indices have d>=sqrt(u), so n_d>=sqrt(e). By the sum budget at most t/4 have H_d>4Y/t. Therefore at least ceil(t/4) distinct primitive packets have both properties, with T<=n_d. In EACH of those packets a single tree has k_d(T) distinct positive five-charge levels >=T, where
  k_d(T)+1 > [ (1/2-eta) ln e - ln 2 ] /
                    ln[(1+12Y/t) u/phi(u)].
This conclusion makes no uniform assumption on maximum or average local complexity. If fewer than t/4 packets have more than K such levels, necessarily
  e^(1/2-eta) < 2[(1+12Y/t)u/phi(u)]^(K+1).
In particular when X=O((ln e)^s) along an unbounded-e sequence (fixed s>0), the denominator in the quantile bound is O(ln ln e) using u/phi(u)<=sqrt(2 omega(u)+1)<=sqrt(1+2 log_3 e) (elementary ordered-odd-prime telescoping). Thus at least ceil(t/4) pairwise disjoint actual trees must EACH have Omega(ln e/ln ln e) distinct five-charge levels >=e^eta. The prior theorem only required a single such tree. This is a necessary distributed high-complexity condition and does not prove impossibility.

## 6. Verification, literature and status

Primary exact BigInt audit.mjs executed twice, identical JSON (verification.json):160 normalizations,650 omitted-factor bounds,38 small full subsource inputs/9 locally admitted,4 protected pairs,0 unprotected-positive pairs in the test,96 binary cuts (48 label/48 own), ZERO five-source cut checks and ZERO low-site-product checks in this full-subsource test,10000 abstract recurrence profiles/4091 satisfying the premises,500 divisor quantile and500 exact totient-product controls. Zero counters intentionally retained.

A separate small SymPy search with factorization limit (unresolved factors rejected) located one locally disjoint five-source pair (m,R,R0)=(1,15,1), A=464881=61*7621, A0=6. Its local S={7,13,19,31,37,61,103,7621}, c=17, own charge=1; core ordinary label3 absent. It does NOT extend to an exact host E (5^15+1 has repeated ordinary factor 3), and is used only to verify the protected pair calculation. Independent standard-library Python with trial division, Mobius normalization and Fraction cancellation, independent.py, executed twice byte-identically after fixing a script-only positional math.prod start argument. Verified the four primary binary pairs plus this additional local five pair, 136 binary cuts,12 five cuts and1000 integer constant checks, and small Mobius omission comparisons. Exact source/output local git hash-object matches remote readback. No extrapolation from finite checks, no actual new H2 solution. Abstract recurrence profiles may not be genuine prime forests. The quantile proof uses the previous paper result, not a new Lean proof.

Literature checked again: M. V. Subbarao and L. J. Warren (1966), DOI10.4153/CMB-1966-018-4; public original problem https://www.erdosproblems.com/1052 and Formal Conjectures source both list OPEN. New related preprint by Mason Hargrave, Unitary perfect numbers with nearly squarefree odd part, Zenodo snapshot v5 published December 1, 2026, DOI10.5281/zenodo.24713536, STATEMENT.md reviewed through supporting results; full PDF retrieval and latest-version link were inaccessible in this turn. Author reports Lean without extra hypotheses for repeated part p^3, conditional computation-backed square/fourth-power results, and smaller repeated exponent exclusions. No claim of independent build or human peer review, and no implication for the present e>=41 branch obtained. This is a targeted review, not a full literature audit.

Original H2 remains OPEN. Protected-cut inequalities give local lower bounds on low-label/low-level mass and restrict radical gaps; quantile inequalities force high-level complexity in many actual disjoint packets. They do NOT prove that the number or size of required sites cannot grow, nor bound X, a or e absolutely. No new Lean acceptance, no official checker/submission, role/lease/beat/note or old-repository operation. No completion percentage increase.
