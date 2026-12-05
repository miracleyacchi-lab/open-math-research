# Degree-independent root disks and one-sided residual costs
2026-12-05 JST. M: elementary mathematical proof; C: executed exact finite regressions; O: original H2 remains open. Start ledger c3111c9d4996fdb0949f461be8f1072baeba263c. Read exact H2 saved blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, LEDGER_SOURCE, VERIFICATION, RESEARCH_WORKFLOW. Compared growing-template-cofactor 4c6463a0be1d05bf0e4a86b0910c8af699b5125b, aggregate-polynomial-root-mass e9f31f101b8412f6e4ac9d96091e399412ebb354, polynomial-top-packet 4908767fff61900aa10701c938755bd113c1a120, leaf-budget-root-mass 11de0a333522d65c72df29d9aca88810720502ed, weighted-order-mass, path-residue-oscillation and relevant ledger records. Targeted continuity, not archive-wide reproof or literature-priority claim. The new step replaces a degree-dependent coefficient-norm/Cauchy bound by a direct complex disk estimate in the recursive tree expression, retaining the leading-coefficient budget separately.

## 1. Exact setting and the root disk

Use E:
 (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
a,e>=1, distinct ordinary primes outside {2,5}. Ordinary valuation one implies unique supply; ordinary child labels strictly decrease. Any actual complete ordinary tree has distinct prime labels and F(T)=prod_(v in T)(1+1/p_v)<2. Take beta in {2,5}, gamma=7-beta, an actual root p dividing beta^n+1, n>=1, and write h_v=v_beta(p_v+1), w_v=v_gamma(p_v+1). Its exact row is
 p_v+1=beta^h_v gamma^w_v prod_children p_c.
Each row multiplier is an even integer. For any positive integer scale L and nonnegative integer j_v write
 h_v=j_v L+delta_v,
where delta_v may be signed. Define d=sum j_v, E=sum max(0,-delta_v), A=sum max(0,delta_v)+log_beta(gamma) sum w_v, c=log_beta 2<=1, and
 R=max({0} union {ceil(max(0,-delta_v)/j_v):j_v>0}).
Then R<=E and R<=L (h_v>=0); at every unmarked vertex delta_v=h_v>=0.

Form f_v(Z)=beta^delta_v gamma^w_v Z^j_v prod_children f_c(Z)-1. It evaluates to p_v at beta^L. Clear beta^E_v where E_v is the sum of negative offset magnitudes in that subtree; the integral recursion is
 P_v=beta^max(0,delta_v) gamma^w_v Z^j_v prod_children P_c-beta^E_v.
The root polynomial P=beta^E f_root has degree d, positive leading coefficient. If d>0 it has a positive real zero: a deepest positively marked vertex has negative constant term and positive value at beta^L; a zero of a child makes its parent f=-1, while the parent is positive at beta^L, so the intermediate value theorem propagates a zero upward.

**Root-disk lemma.** For every complex z with |z|>=beta^(R+1), every f_v(z) has modulus >=1. Induct upward. When j_v>0, beta^delta_v |z|^j_v >=beta^j_v>=2 by definition of R; when j_v=0 the coefficient beta^delta_v gamma^w_v is its actual even multiplier >=2. All child absolute values are >=1, so subtracting 1 leaves absolute value >=1. This also holds for constant subtrees. Thus all complex zeros of P have modulus strictly below beta^(R+1), independent of d, total number of vertices, branching or depth. For nonnegative offsets R=0, the radius is simply beta.

**Leading-coefficient bound.** LC(P)<=beta^A. At a nonconstant subtree, the leading coefficient is the multiplier beta^max(0,delta) gamma^w times the child leading coefficients. At a constant subtree every j=0, E_v=0, delta=h; its actual positive label is at most the product of its multipliers (induction). Therefore the claimed leading bound follows even with arbitrarily many vertices. Independently the exact cancellation identity gives
 log_beta p=d L+A-E-log_beta F(T),
so dL+A-E-c < log_beta p <= dL+A-E, and the total own charge H(T)=dL+sum delta <=dL+A.

## 2. Local resultant bound, including signed offsets

Suppose d>0 and L>=E+2. Since E>=R, x=beta^L lies outside the disk by distance at least beta^(L-1)>beta^E. In any factorization of P into primitive nonconstant integer factors and integer content, each nonconstant factor has absolute evaluation at x greater than beta^E: its integer leading coefficient has absolute value at least one and each complex root is in that disk. But P(x)=beta^E p, p an ordinary prime. Therefore precisely one nonconstant irreducible factor P0 occurs, with multiplicity one, and its value is divisible by p (otherwise a factor's value would divide beta^E). It retains the positive real zero; its degree is d and LC(P0)<=beta^A.

Choose q>=0 nearest to n/L (either tie), r=n-qL, |r|<=L/2, q<=n/L+1/2. T(Z)=beta^max(r,0) Z^q+beta^max(-r,0) is positive on the positive real axis and T(x) divisible by p, since multiplying by beta^min(r,0) gives beta^n+1. Hence Res(P0,T) is a nonzero integer divisible by p. For q=0 use the nonzero constant resultant. Using the actual root disk and leading coefficient,
 |Res(P0,T)| <= beta^(q A) (2 beta^(q(R+1)+|r|))^d.
Comparison with the exact lower bound on log_beta p yields
 dL+A-E-c < q A+d(q(R+1)+|r|+c),
 L/2 < (q-1) A/d+E/d+q(R+1)+(1+1/d)c.
Since q-1<=n/L and c<=1, this implies
 **L^2 < 2n(R+1+A/d)+(R+5+2E/d)L.**                    (1)
For smaller L we have L<=E+1. Thus in all cases with d>0
 L<=max(E+1, R+5+2E/d+sqrt(2n(R+1+A/d))).
No hypothesis on q or factor classification is required beyond the stated large-scale branch. This is not a claim every resultant is nonzero at smaller scales.

For nonnegative offsets E=R=0 and L>=2, (1) becomes
 **L^2 < 2n(1+A/d)+5L,**
 **log_beta p < 5d+A+sqrt(2nd(d+A)).**                 (2)
The latter also bounds H(T) weakly. If L=1 or d=0, the trivial exact cancellation bounds suffice for the following uniform envelope. Unlike the earlier degree-dependent coefficient estimate, (2) costs only A/d in the scale estimate; neither the disk radius nor the leading-coefficient bound contains the number of positive-degree terms. These are elementary resultant and polynomial arguments, not an application of the ineffective algebraic gcd theorem.

## 3. Aggregate suppression with growing parameters, at either transfer endpoint

For each tree independently, allow any L>=1, nonnegative j_v, delta_v with h_v=j_v L+delta_v. Fix B>=0,D>=1, possibly depending on n; take ALL trees in the chosen disjoint actual collection that admit
 sum_v(delta_v+w_v)<=B, sum_v j_v<=D.
Set kappa=3 for beta=2, 1 for beta=5 and the integer
 V=5D+kappa B+ceil(sqrt(2nD(D+kappa B))).
Since A<=kappa B, (2) and its trivial branches give log_beta p<=V and H(T)<=V, so every own valuation in such a tree is also <=V.

Let Q_low be the product of all admitted roots. Let H,W be the total own/cross charge in the entire given collection, or the actual corresponding sums over just the admitted trees if available. These are actual upper budgets, not assumed constants. Choose one genuine leaf per admitted tree. A mixed leaf has h,w>=1, label beta^h gamma^w-1, and w<=B. Chosen leaf pairs are distinct by ordinary supply. For each w in 1..B, if m_w leaves have that w then their h sum is >=m_w(m_w+1)/2. Consequently M=sum m_w satisfies M^2<=B sum m_w^2<=2BH, and M<=W. For B=0 the mixed count is zero.

For beta=2 a pure chosen leaf has w=0, label 2^h-1 prime, so h prime, and chosen exponents distinct, h<=V. For beta=5 a pure dyadic leaf has h=0, label 2^w-1 prime, so w prime <=B; also every chosen leaf costs at least one cross unit. Thus
 **log2 Q_low <= V[pi(V)+min(W,sqrt(2BH))],**
 **log5 Q_low <= V min(W, pi(B)+sqrt(2BH)).**            (3)
Here pi(x) counts primes <=x, and pi(0)=pi(1)=0. All depths and numbers of trees allowed. Pure leaf exponent count is independent of the location of positive-degree marks. The additional mixed-count estimate is an elementary consequence of distinct pairs with bounded cross coordinate, not a statistical assumption.

For V>=16, elementary pi(V)<=9V/log2 V: the binomial bound on prime products in dyadic intervals yields theta_2(x)<4x; primes above sqrt(x) cost >=(log2 x)/2 each, while the lower part counts <=sqrt(x)<=x/log2 x. (3) is exact even without using this estimate.

For a sequence n->infinity, suppose D(D+B+1)=o(log n). Then V=O(sqrt(nD(D+B+1))), log V>=0.5 log n. The binary pure term is o(n). The mixed term is o(n) if EITHER
 W sqrt(D(D+B+1)/n)=o(1)
or
 B H D(D+B+1)/n=o(1).
Thus log2 Q_low=o(n). The analogous two sufficient conditions work for beta5 as well (in the second case pi(B) V=o(n)). At the small-cross endpoint W<=X for binary or W<=Y<3X for five, and e.g. B,D<=log(n)^eta for any fixed 0<eta<1/2 with X=O(n^(1/2-delta)), delta>0, is sufficient. This extends the previous growth requirement D^2(B+D+1)=o(log n), but uses nonnegative offsets. At the large-cross endpoint the alternative H can be useful: in the binary full source H=a-Y, so for B,D<=log(a)^eta, a-Y=o(a/log(a)^(3eta)) is sufficient even without a small X assumption. In the five source H=e-X, similarly e-X=o(e/log(e)^(3eta)) suffices. These are alternative asymptotic regimes, not assertions that either endpoint exhausts all actual solutions. Intermediate transfer and unrestricted template complexity remain.

## 4. Stronger minimum-residual inequality and the exact price of signed offsets

For every actual tree T and integer D>=1 define b_D^+(T) to be the minimum of sum(delta_v+w_v) among L>=1, j_v>=0, delta_v>=0, h_v=j_v L+delta_v and sum j_v<=D. Define b_D(T) as in the previous report with signed offsets and objective B=sum(|delta_v|+w_v). Both minima exist: their cost sets are nonempty subsets of nonnegative integers, using all j_v=0. No assumption that these costs are small in actual E.

For ANY binary collection with log2 Q>=n/2, along an escaping sequence with D^2=o(log n), W=o(sqrt(n/log n)), we prove eventually
 **sum_T b_D^+(T) >= sqrt(n log2 n)/(3072 D).**         (4)
Proof. B0=floor(log2 n/(2048D)), eventually B0>=D and B0>=log2 n/(4096D). Use (3) on trees with b_D^+<=B0. Their V0<=3sqrt(n D B0) for all sufficiently large n: D+3B0<=4B0, sqrt(8)<3 and 5D+3B0+1=o(sqrt(nDB0)). Then 9 V0^2/log2 V0<=162 n D B0/log2 n<=162 n/2048<n/8. Also V0 W=O(sqrt(n log n) W)=o(n). Thus the complementary trees carry log mass >=n/4. For each high tree b=b_D^+>B0>=D, use its minimizing representation: V(n,b,D)<=9b+3sqrt(nDb). Summing gives
 n/4 <= (9+3sqrt(nD/B0)) sum_high b <=12sqrt(nD/B0) sum_high b,
because B0<=nD eventually. This implies (4). For the full binary source n=a and a>=10, log2 Q>a-5>=a/2 by the inherited v5(source)<=2. Applies also to any qualifying large subcollection or odd quotient. The assumption W=o(sqrt(n/log n)) is not known for all E. The same proof permits W large if H=o(nD/(log n)^2), by substituting the mixed count in (3); that endpoint may give a weaker result than the actual cross budget alone. A fixed positive mass fraction other than 1/2 is obtained by scaling B0 and the final constant, not a proof that every primitive component has such a fraction.

**Exact cost conversion.** For a signed representation let d=sum j_v and R as in section 1. Its B=sum(|delta_v|+w_v). If L-R>=1, set L'=L-R and delta'_v=delta_v+j_v R>=0 with same j_v. The new cost is <=B+dR. If L=R, take all j'_v=0,L'=1; cost H(T)+W=dR+sum delta+W<=B+dR. Since a one-sided representation has R=0 and R<=B for every signed representation,
 **b_D^+(T)=min_(signed reps, sum j<=D)(B+dR),**
 **b_D(T)<=b_D^+(T)<=(D+1)b_D(T).**                   (5)
All transformations preserve the actual tree, own exponents, and degree cap. In particular (4) implies for the ORIGINAL signed objective
 **sum_T b_D(T) >= sqrt(n log2 n)/(3072 D(D+1))**      (6)
under D^2=o(log n), W=o(sqrt(n/log n)). For D>=1 this is at least sqrt(n log2 n)/(6144D^2). The previous report used D^3=o(log n) with constant 17920 in the D^-2 bound. The order in D of the one-sided cost improves to D^-1; no D^-1 improvement for arbitrary signed minima is claimed. More precisely for ANY minimizing signed representations the sum of their b_D(T)+d_T R_T is at least the lower bound (4). If their total unweighted residual is small, the degree-weighted negative offsets must pay the missing cost. This isolates the obstruction instead of assuming it away.

## 5. Verification and limitations

Executed audit.py under Python/SymPy 1.14.0, twice, identical output by cmp. Local Git blobs audit.py 4a58e0c9f17faa422e7009c88ff8f934e02a03fb and verification.json a6407aeb27088d7202ae734a18bcf41ec2df5f78 match remote readback exactly. SHA256 respectively 3ac55d53144873c9094531aab170b7c51a60982aa8d7f29c07ed59c5919cc1ac and e3f48dfcaaabfd09d4455d4b866c698f257636f0b949c4b016abafe3ae6da807. Counts: 450 synthetic trees, 1382 recursive encodings and leading bounds, 8292 Gaussian-integer evaluations on/outside the disk, 1041 positive-root brackets, 780 one-sided cost conversions, 51 locally admissible ordinary root occurrences/482 representations, 154 large-scale irreducibility and signed inequality checks, 102 exact nonzero resultant checks, 52 resultants deliberately skipped because q>128 (their source divisibility and scale inequality checked separately), 62 one-sided scale/mass envelopes, all 65536 subsets of a 4x4 positive-pair grid for the mixed leaf bound, 5000 integer low-mass-envelope checks. Synthetic labels may be composite/repeated; local trees need not extend to a full E/H2 solution. One syntax error in the initial script was corrected before successful runs. Same implementation replay, not an independent second proof. Finite Gaussian samples are not the root-disk proof. Local Lean/lake not installed; no new formal acceptance. No new external analytic theorem used in this proof. No old-repository, official checker/submission, assignment/role/lease/beat/note operation.

Original H2 remains OPEN. New disk estimate, aggregate bounds, and stronger residual growth do NOT establish an absolute a,e,X bound, or a uniform upper bound on minimal residual. In particular no proof of bounded one-sided degree, or a small residual in any arbitrary escaping family, has been obtained. This is progress on a conditional finiteness mechanism and on necessary growth, not proof of unrestricted finiteness. No completion-percentage increase.
