# Erdős 1052 — rational-limit ordered-support growth, and a uniform cap for sparse support

**2026-12-03 JST. Original H2 is still open.** M = paper proof, C = executed exact arithmetic, P = uncompiled Lean candidate, O = open. This report does not increase the claimed completion rate. The new method does not assume an upper bound on the number of leaves, mixed vertices, depth, or either exponent. Its explicit finite cap requires a different, strong condition on the spacing of the ordinary prime labels, whose universal validity is NOT established. The necessary density theorem for hypothetical divergent families requires no such spacing assumption.

## 0. Target and offline provenance

Unchanged problem ID: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Historical official proof path: `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`.
Parent path: `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.lean`.
Historical recorded parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`; target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` at integration `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`. Historical mathlib manifest revision `0df444a360eaa60ab8c11dca51a86af692955474` (previously reported v4.33.1). These are inherited records, not newly authenticated files or a newly verified toolchain. `target_from_log.txt` preserves the previous manual reconstruction of the displayed type from the user log, not a byte-identical copy of the parent. The exact parent and official checker are not available in this runtime. Two immediately preceding archives were checked against their internal SHA256 manifests, 14 entries each (see `prior_integrity.txt`). We did not spend time re-auditing all other archives. Novelty is relative to accessible research only. No remote communication was attempted, as instructed on December 3.

Use the previously established complete two-source normalization K05/K06. For positive integers a,e and a finite set P of distinct primes excluding 2 and 5, the exact equation is

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.    (E)

Here a=v2(n), e=v5(n), and the original H2 has e>=41 and its additional restrictions. The arguments below use consequences of (E) on a larger domain, not a change to the official H2. Each ordinary prime is supplied exactly once by one of the sources or by one ordinary parent q, as a prime divisor of q+1. All ordinary factors of p+1 are simple and their labels are in P. A child is strictly smaller than its parent. The two source forests D2,D5 partition P. Define h_p=v2(p+1)>=1, t_p=v5(p+1)>=0, c=v5(2^a+1),

    X=c+sum_{p in D2} t_p,     Y=sum_{p in D5} h_p,
    F(S)=prod_{p in S}(1+1/p).

Telescoping and the exact valuation budgets give

    F(P)=2/[(1+2^-a)(1+5^-e)] < 2,
    F(D2)=(5^X/2^Y)/(1+2^-a),
    F(D5)=2^(Y+1)/[5^X(1+5^-e)],
    1<=X<=e, Y=floor(log2(5^X)), 2X<=Y<=a.                          (1)

In particular no bound on X is assumed. We use the inherited exact forest and tail methods, not count them as new theorems. The genuinely new step is the upper recurrence on all successively encountered labels when rational separation has not already occurred, plus its consequences for persistent infinite forests and an explicit finite spacing-class cap.

## 1. Prefixes, frontier denominators and arbitrary-width tails

These arguments apply to any finite or countable set S of distinct ordinary primes with downward closure and unique ordinary supply (at most one ordinary parent), and F(S)<=2. In the countable case, F is the increasing limit of finite prefix products, which exists by boundedness. An ordinary parent need not exist at a terminal root. This includes the actual source forests and their diagonal limits.

At a cutoff z>=3, the included set A={p in S:p<=z} is downward closed. Let R be the product of those members with no ordinary parent in A (the frontier), and H,W the sums of h_p,t_p in A. Then

    f=F(A)=2^H 5^W/R.                                               (2)

This follows by cancelling every ordinary child of an included parent, exactly once. Empty products are 1. If the next label w exists, we may move the cutoff to w-1 without changing A. Let r_f be the frontier count and j=floor(log5 w).

Select one ordinary child of each internal vertex; the selected upward edges partition the whole set into disjoint paths, each starting at a genuine leaf. This is valid even in the countable case: every downward path terminates, and there is at most one parent. Along a selected edge p->q, q+1 is a multiple of 2p, so q>=2p-1. Hence a path starting at p0 has reciprocal sum <=2/(p0-1) by comparison with p_i>=1+2^i(p0-1). Outside A, a path either starts at a high leaf or is an anchored tail of a path starting in A. Anchored tails have distinct frontier vertices of A, so their total reciprocal sum is <=2r_f/(w-1). A high leaf p=2^h5^t-1 contributes at most 4/(p+1) to the sum of its whole path. Distinct leaves have distinct pairs (h,t), h>=1,t>=0.

The smooth grid sum over m=2^h5^t>w is bounded by

    sum 1/m <= [2(j+1)+5/4]/w.                                      (3)

For t<=j the dyadic geometric tail contributes <2/w for each t. For t>j the sum over h>=1 and t>j equals 1/(4*5^j)<5/(4w). Thus the high-leaf tails contribute at most [8(j+1)+5]/w. For F<=2, the product difference is at most twice the sum of the high reciprocals: for a finite tail, use

    1 - prod_{p in tail}(1 - 1/(p+1)) <= sum_{p in tail}1/(p+1),

then take increasing limits if necessary. Consequently

    0 <= F-f <= [4r_f+16(j+1)+10]/(w-1).                           (4)

This inherits the earlier frontier-gap result; it is recalled to show there is no width/depth restriction. There is also a uniform tail at a fixed arbitrary cutoff B: the same anchored-path proof gives a bound tending to zero uniformly, because r_f is no greater than the number of leaves <=B, and that number is at most floor(log2(B+1))*(1+floor(log5(B+1))). In fact each component of a finite downward-closed prefix contains a leaf of the whole forest. This uniform convergence justifies the diagonal-limit argument in Section 4.

## 2. M — a universal ordered-label recurrence

Let T be a positive rational target with denominator <=2^d, d>=0, and F<=T, F<=2. Consider a prefix with f<T, next label w, and put

    S0 = sum_{p in A} ceil(log2 p),  k=ceil(log2 w),
    U=d+S0+8.

Since the ordinary labels are odd primes >=3, ceil(log2 p) is their integer bitlength. By (2) and the rational cross product,

    T-f >= 1/(2^d R).                                                (5)

Also r_f<=S0, R<=2^S0, and j<=k. Call a cut GOOD if there is no next label, or if

    w-1 >= 2^(d+1) R (4*S0+16*k+26).                                (6)

In the second case (4) is <=1/(2^(d+1)R); in the exhausted case it is zero. Thus, if f<T,

    T-F >= 1/(2^(d+1)R)                                              (7)

at every good cut. If instead the next label exists and the cut is not good, the oddness of w gives w-1>=2^(k-1), and

    2^(k-1) < 2^(d+1+S0)(4*S0+16*k+26)
            <= 2^(d+S0+6)(S0+k+1).

Since U=d+S0+8, this implies

    2^k < 2^(U-1)(U+k).                                             (8)

For U>=1, (8) forces k<2U. Indeed, if k=2U+j (j>=0), then 3U<=2^(U+1) and 3U+j<=2^(U+1)*2^j by elementary induction. Consequently 2^(U-1)(U+k)<=2^k, contradiction. Inserting k<2U back into (8) gives k<=U+ceil(log2(3U)). After including w the new U is U+k, so at every non-good cut

    U_next <= 2U+ceil(log2(3U)).                                    (9)

This is a deterministic relation at *every* next label while a rational separation is unavailable. It does not require that the forest consist of a fixed number of paths or that the vertices be roots of a particular cyclotomic packet. It is not a lower bound on X or a new finite congruence sieve.

### Exact envelope of the recurrence

Start at any fixed integer B>=3, with at most B labels <=B. Put

    u=d+8+B*ceil(log2 B),  C=2u,  c=ceil(log2(6u)).

The actual initial U_0<=u. Since u>=8, 6u<=2^(u-1) (base u=8, then induction), so c+1<=u. If all cuts before the first n high labels are not good, induction in (9) gives

    U_n + c+n+1 <= (u+c+1) 2^n <= 2u 2^n.                           (10)

Base case is U_0<=u. If the claim holds at n, then ceil(log2(3U_n))<=c+n. Therefore U_(n+1)+c+(n+1)+1<=2(U_n+c+n+1), proving the claim. All constants here are explicit and elementary. In a finite proof this applies only up to the first good cut or exhaustion, not after it.

## 3. M — a genuine uniform a cap with arbitrary forest sizes under a spacing condition

Fix integers B>=3, r>=1, J>=0. List the ordinary prime labels >B in increasing order p_1,...,p_l (possibly empty). Set K=2^(2r). Call a consecutive gap FAST when p_(i+1)>=p_i^K, and SLOW otherwise. Let J(S) be the maximum number of pairwise edge-disjoint blocks of r consecutive slow gaps. Equivalently, sum floor(L/r) over all maximal runs of L slow gaps. Assume the following **additional spacing condition**, with the SAME B,r,J throughout the class of solutions:

    J(P) <= J.                                                     (SC)

There is no assumed upper bound on the number of slow gaps individually when r>1. For instance, alternating short slow runs and fast gaps may have unboundedly many slow gaps while J(P)=0. There is no bound on the number of leaves or other exceptional vertices in (SC).

**Inheritance.** Every subset of the ordered support satisfies the same bound. A slow gap between two consecutive retained labels cannot contain any original fast gap, since increasing labels imply that any contained original fast jump forces the retained jump to be fast. A block of r retained slow gaps therefore contains at least r consecutive original slow gaps. Disjoint retained blocks yield disjoint original blocks. Thus J(D2)<=J(P) and J(D5)<=J(P). This applies to subsets by numerical order, not just forest subtrees.

For a finite S with F<T, F<=2, denominator(T)<=2^d, satisfying (SC), define

    u(d)=d+8+B*ceil(log2 B),
    s(d)=bitlength(4*u(d)),   N(d)=r*(2J+s(d))+1,
    G(d)=d+1+2*u(d)*2^N(d).                                         (11)

Here bitlength(m) is the unique integer s>=1 with 2^(s-1)<=m<2^s. We prove the uniform gap

    T-F >= 2^(-G(d)).                                                (12)

If there are at least N high labels, partition their first N-1 gaps into disjoint blocks of r. At most J blocks are all slow, so there are at least m=J+s fast jumps. Thus log2(p_N)>=K^m=2^(2r(J+s)), since p_1>=2 and other jumps increase the logarithm. If the first N high labels were all preceded by non-good cuts, (10) would give

    log2(p_N) <= U_N <= 2u 2^N = 4u 2^[r(2J+s)].

But 2^(rs)>4u, by r>=1 and s=bitlength(4u), a contradiction. Therefore there is a good cut before inclusion of the Nth high label, or the support is exhausted earlier. In either case it is preceded by n<N non-good steps. At that cut R<=2^(U_n)<=2^[2u 2^N]. Now (7) proves (12). This is an unbounded-range argument: no numerical cutoff for prime sizes or a,e is searched. The bound on the number of labels that must be encountered before separation is *proved* by the spacing condition.

Apply (12) first to S=P, T=2, d=0. Using (1),

    2^(-G(0)) <= 2-F(P) < 2(2^-a+5^-e) <= 4*2^(-2X).

The strict inequality follows from positive a,e and the exact product formula. Hence

    X <= X0 := floor((G(0)+1)/2).                                   (13)

Apply (12) next to S=D2, T=5^X/2^Y, with d=3X0. This is permitted by inheritance and Y<3X<=3X0. The exact target correction is

    T-F(D2)=T/(2^a+1)<2^(1-a).

Combining this with (12) yields a<G(3X0)+1, so

    a <= G(3X0).                                                    (14)

This is a uniform integer upper bound over **all exact balances satisfying the fixed spacing condition**, with no X cap and no finite L/K forest assumption supplied in advance. It handles the bounded-X and unbounded-X regimes of that class together. It is NOT an absolute upper bound for original H2: no proof is known that the original hypotheses imply (SC) for any fixed B,r,J. The numerical size of (14) is deliberately very loose; reducing its constants does not address that missing implication.

## 4. M — necessary density for EVERY hypothetical divergent family (no spacing assumption)

Suppose a_j tends to infinity through actual exact balances. Extract a subsequence on which either X_j is constant X or X_j tends to infinity. On the chosen side, take a diagonal subsequence on which membership of every fixed ordinary prime is eventually constant. The persistent set inherits downward closure, unique ordinary supply, and the smooth-leaf condition: these are finite-label conditions for each fixed vertex and its factors. Uniform tail convergence from Section 1 identifies the product of the persistent set with the limit of the original products. Explicitly:

- BOUNDED X: use the binary source D2. Then Y=floor(log2(5^X)) is fixed and the persistent set has product T=5^X/2^Y. It must be infinite: a finite ordinary prime product has odd reduced denominator, whereas this target has even denominator (Y>=1). We do not require the actual leaf counts to be bounded, or the source exponents to form a divisibility chain.
- UNBOUNDED X: use the full ordinary support P. Then a_j>=2X_j and e_j>=X_j imply both exponents tend to infinity; the persistent product is T=2. Again the persistent support must be infinite. A nonempty finite set cannot give 2, since its largest prime p cannot divide any numerator q+1 (q is another odd prime <=p), and thus remains in the reduced denominator. The empty product is 1. If just one source has a finite persistent set, its ratio is rational and the other source has rational persistent product as well. If both source sets are infinite, no rationality of each separate source is asserted.

In either regime, denote the resulting infinite set by S*, its rational product by T, and its reduced denominator by D<=2^d (take d=Y or d=0 in the two principal cases). Every finite prefix has f<T because infinitely many factors >1 remain. No cut can be good: (7) would contradict F(S*)=T. Consequently (10) applies for all n, where p_n is the nth label above B. This yields

    log2(p_n) <= 2u(d) 2^n,
    number of labels <=z >= log2(log2 z)-O(1) as z->infinity.       (15)

For the last statement, if n labels above B have appeared below z, the next label p_(n+1)>z gives log2(log2 z)<n+1+log2(2u). Constants depend on B,d but not on depth or number of leaves. Thus every hypothetical divergent sequence has an infinite persistent set which is not arbitrarily sparse in the log-log scale. In particular a persistent set satisfying (SC) with fixed parameters is impossible, by the same N-step contradiction. This last obstruction is only to sparse limits, not to all possible limits.

## 5. M — sharper multi-ray constraint when the persistent set has finitely many leaves

This is a refinement of (15) in a class of limits, not an assumed bound on the actual solutions. It extends the sparse-growth obstruction to any finite number of infinite selected paths without assuming rationality of any individual ray.

Suppose the persistent set S* from Section 4 has finitely many leaves. The selected upward paths in Section 1 are then finitely many, of which k>=1 are infinite. All finite paths together have finitely many labels. Choose B above all those labels and above the first label of every infinite path. Let R0 be the product of the terminal labels of the finite paths (or 1 if there are none). Every frontier label of a prefix is the last included label of some selected path; this assertion only gives an upper bound, since a selected path may stop at a vertex whose unselected parent is already included. Therefore, once n>=k high labels have appeared, the frontier product satisfies

    R <= R0 * prod_{j=0}^{k-1} p_(n-j).                              (16)

Indeed each of the k distinct last included labels of the infinite paths is <= the corresponding order statistic among the k largest included labels. Every high tail now lies in one of the k infinite paths, so F-f<=4k/(w-1), by the reciprocal sum and F<=2. Since T=F and the exact reduced denominator is D, the positive rational gap is >=1/(D R). Thus

    p_(n+1)-1 <= 4k D R0 prod_{j=0}^{k-1} p_(n-j).

Let l_n=log2 p_n and c=log2(4kDR0+1). For n>=k we get the recurrence

    l_(n+1) <= c+sum_{j=0}^{k-1} l_(n-j).                             (17)

For k=1, l_n=O(n), a necessary condition for a rational limit. This is only a density constraint; the earlier special pure single-ray irrationality is stronger and is not counted again.

For k>=2, let lambda_k be the unique real number in (1,2) satisfying

    sum_{i=1}^k lambda_k^(-i)=1.

Existence/uniqueness follows from strict monotonicity and the values at 1 and 2. Shift the logarithms by c/(k-1), which cancels the constant in (17). Choose A large enough to bound the first k shifted terms by A*lambda_k^n. Induction then gives l_n<=A*lambda_k^n for all n. Thus

    number of labels <=z >= ln(ln z)/ln(lambda_k)-O(1).              (18)

For each infinite path i, with its own increasing labels q_(i,m), define

    g_i = liminf_{m->infinity} (log2 q_(i,m))^(1/m) in [1,+infinity].

If g_i>1, any rho_i with 1<rho_i<g_i gives eventually log2 q_(i,m)>=rho_i^m, hence at most ln(log2 z)/ln rho_i+O(1) of that path's labels below z. Combine the finitely many paths, compare with (18), and let rho_i increase to g_i. With 1/ln(1)=+infinity and 1/ln(+infinity)=0, this proves the necessary restriction

    sum_{i=1}^k 1/ln(g_i) >= 1/ln(lambda_k).                          (19)

In particular at least one g_i<=lambda_k^k. For k=2, lambda_2=(1+sqrt(5))/2, so at least one ray must have logarithmic growth base at most (3+sqrt(5))/2. A collection of k infinite rays whose logarithmic growth bases all exceed lambda_k^k cannot realize the rational persistent target. If a ray has eventual per-step logarithmic growth factor at least c_i, then g_i>=c_i. This permits applying (19) directly to such jumps. The condition excludes simultaneous superlacunarity even in a multi-ray limit. It does not exclude slower rays, and does not claim that products of several individually irrational ray products must be irrational. Infinite-leaf limits have only the general restriction (15) here.

## 6. Executed regressions and formalization status

`audit.py` uses exact Fraction arithmetic, trial division and recursive supply construction. `verify.py` independently uses a smallest-prime-factor sieve, iterative supply traversal, integer cross-products, and bitmask interval compression. Both use only Python standard library. They agree byte-for-byte with `verification.json` and `independent.json`. `RUN.sh` re-executes both and compares the two saved outputs. Executed counts:

- 275 single-root local prime forests and 88 disjoint two-root local forests (not asserted to be full solutions), and three exact small balances (a,e)=(2,1),(6,1),(18,4), all outside original H2.
- 3,805 prefix identities, 3,442 positive cross gaps, 3,073 tail inequalities, including 17 good-cut controls, and 3,056 no-good-cut recurrence controls. 369 exhaustion controls.
- 1,017 bitlength boundary controls, 21,357 recurrence envelope controls, 8,125 growth-contradiction parameter controls, and 3,321 end-to-end finite cap controls (including explicit successful good cut/exhaustion).
- 699,048 finite Boolean-word/subsequence/block-width inheritance controls; 1,728 shifted finite-width recurrence identities. The former count is across all tested word masks, subsequences and four widths, not the number of distinct prime forests.

These finite checks are regression evidence for the arithmetic implementation, NOT a finite search replacing the general proofs. No claim of infinitely many Mersenne primes or any general theorem about prime gaps is needed. `GapGrowthArithmetic.lean` is a seven-declaration auxiliary candidate with standard `Mathlib` import and explicit axiom-report commands, covering positive rational cross separation, the half-gap implication, doubling comparison, the no-good-cut bitlength bound, the finite recurrence envelope and the growth contradiction. The complete forest-tail and limit arguments, spacing inheritance, and official H2 integration are still paper proofs. `environment.log` records that Lean, Lake and Elan are absent in this runtime; neither compilation, official checker nor new axiom audit was executed. New kernel-accepted theorem count is ZERO. This file is not a one-file official solution and does not redefine H2. No unproved global spacing hypothesis is added to the official theorem.

## 7. O — exact remaining obligations

For bounded X, the binary persistent rational product requires the density (15); if its leaves are finite, its rays must also satisfy (19). The prior finite-source-core result still allows such dense residuals. No contradiction with the actual source order conditions is obtained for all of them. For unbounded X the same necessary conditions hold for the union; slow, dense persistent forests, including infinite-leaf forests, are not excluded. The earlier paired-packet transfer cap has not proved a universal bound on local packet charges. The new explicit cap (14) requires a fixed uniform J in (SC), and this is NOT proved from the original H2 or from either exact source product. The spacing condition should not be silently assumed for arbitrary prime labels. The principal open task is to control the dense residual via exact source factorization, unique supply and orders, or otherwise exclude all such divergent families. No absolute a bound, no claim of closure of the bounded/unbounded X regimes, no progress percentage increase. Do not spend effort merely increasing finite congruence sieves or imposing arbitrary extra structural constraints without addressing their universal validity.

No changes to assignment, problem ID, official proof path, lease or automation frequency; no PR or official submission. All new materials are offline and unpublished.

## Sources and inherited records

- `erdos1052_frontier_gap_20261202.zip`, prior frontier-sensitive reciprocal-tail argument and rational-prefix separation; the new recurrence (9) and its consequences above use this argument.
- `erdos1052_persistent_core_20261203.zip`, prior bounded-X persistent source core and full/one-source limit alternatives; `erdos1052_cyclotomic_charge_20261203.zip`, paired-packet charge cap. Both preceding manifests checked locally in this run. Prior single-ray irrationality and relaxed multi-ray model are not reused as general irrationality claims.
- Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (historical path method; no fresh fetch and no claim that it solves H2).
- Historical parent: https://github.com/lefttosolve2/open-math-agents/pull/42923 . Historical pinned target reference: https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt . Neither reference was fetched or newly verified in this run.
