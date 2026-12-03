# Erdős 1052 — uniform pure-prefix gap and two-source parity caps (2026-12-02)

M = mathematical proof, C = exact finite certificate, P = uncompiled formalization candidate, O = open. The original H2 is still O. These are upper bounds on complete infinite structural classes, not a larger finite exponent search or a new lower-bound-only campaign.

## Provenance and target

The first and one later attempt to retrieve the current shared index returned HTTP 429. Do not overwrite the shared ledger from stale contents. The immediately preceding research sessions had retrieved the index (blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc) and ledger, but this run cannot certify their current versions, current parent/PR status, or complete novelty comparison. Use the previously pinned exact target at commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40, target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, and parent blob bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. The existing exact-balance/unique-supply facts K04–K06, and the earlier frontier-tail argument, are inherited, not counted as new formal results. The earlier 3-free pure-forest bound is related; the calculation here permits 3 and one low mixed vertex. Novelty beyond accessible records is not asserted.

Let a,e be positive integers, e>=41 for H2, and P the finite set of ordinary distinct primes other than 2,5, with exact positive balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p.     (E)

Every ordinary prime has exactly one supplier (one source or one parent), no ordinary prime square divides the left side, and ordinary children of p are precisely the ordinary prime divisors of p+1. Write p+1=2^h 5^t prod(children), h>=1,t>=0. A mixed vertex means t>0. The two complete source forests partition P. Define X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h; Y=floor(log2(5^X))<=a. The paper proof below uses (E), uniqueness of supply, e>=41, and stated prefix hypotheses only. The count corollary additionally uses the inherited K04 v5(2^a+1)<=2. The inherited prior M/C X>=20 implies a>=46, but the new upper bounds are proved independently of that lower bound.

## M1. Pure paths, with branching allowed

For a complete finite forest prefix S={p in P:p<=B}, all ordinary children of each included vertex also lie in S. Choose the smallest child at every nonleaf of S. Selected links decompose S into disjoint upward paths starting at distinct actual leaves (possibly ending at a prefix frontier). For consecutive p,q on such a path, q>=2p-1. Hence the product of (1+1/q) over any finite path starting at p is bounded by U(p)=(p+1)/(p-1): compare termwise with q_j=1+2^j(p-1), whose product telescopes to (p+1)2^k/(1+2^k(p-1)).

For a path segment having only pure successors (t=0), if the next node q is a branching parent then q>=L(p)=2p(p+2)-1, since another child is an odd prime strictly larger than the chosen smallest child p. If unary, q=2^h p-1. Use E(p)=U(p) at p>=10000; for p<10000 define

    E(p)=(1+1/p)*max(1, U(L(p)), E(q) for ordinary prime unary q<L(p), q<10000, U(q0) if such a unary q0>=10000 but <L(p) exists),

where q0 is the least dyadic unary candidate >=10000, primality not required. The recurrence terminates because q>p. It is an upper bound for any pure segment: branching or large unary successor has the unrestricted tail U, all smaller unary successors occur among the finite exact prime tests, and termination costs 1. No bound on actual h, path length, or branching is imposed.

A pure leaf is 2^h-1 prime, hence h prime. The only ones for h<17 are 3,7,31,127,8191. Independent exact calculations give path caps respectively 1440/967, 8192/6583, 8192/7791, 8192/8127, 4096/4095. For h>=17 only odd h need be considered, even allowing composite values. U(2^h-1)=1/(1-2^(1-h)). Since sum_{odd h>=17}2^(1-h)=1/49152, the product of these factors over any finite set is <=49152/49151 (use prod(1-x_i)>=1-sum x_i). Thus every pure forest, and every collection of disjoint pure leaf-starting segments, has product at most

    C = 1180591620717411303424/600933325557896522919 < 1.964597.

For a prefix with exactly one mixed vertex p, stop the pure segment before p, and bound the remaining path beginning at p by U(p). Other paths are pure leaf-starting segments; if p is itself a leaf, it simply starts the extra path. Hence F_B=prod_{q in S}(1+1/q)<=C U(p). This uses no restrictions on other leaves, branching, or high nodes.

## M2. Unrestricted high tail and direct exponent upper bound

Write r for the number of frontier roots of S. Each high path outside S begins either at a genuine high leaf or above a distinct low frontier root. This time arbitrary t and h are allowed. The same selected-path comparison gives sum_{p>B}1/p <= 2r/B+4G(B), where

    G(B)=sum_{h>=1,t>=0,2^h5^t>B+1} (2^h5^t)^(-1).

For k=floor(log_5(B+1)), h_t the least positive integer with 2^h_t 5^t>B+1, its exact value is sum_{t=0}^k 2/(2^h_t 5^t) + 1/(4*5^k). This includes ALL smooth leaf candidates, no primality needed. Anchored paths have reciprocal sum <=2/B; genuine leaf p0=2^h5^t-1>B has sum <=2/(p0-1)<=4/(2^h5^t). Since F(P)<2 by (E),

    F(P)-F_B = F(P)*(1-prod_{p>B}p/(p+1)) <= 2 sum_{p>B}1/p <= D(B,r)=4r/B+8G(B).

This is uniform over arbitrarily many high mixed vertices, arbitrarily large p, and arbitrary tree shape. The gap thresholds below are **lower bounds on F(P) implied by a putative large a**, not upper bounds assumed on a. Put T(A)=2/((1+2^-A)(1+5^-41)). If a>=A and e>=41 then F(P)>=T(A).

Use B0=65536, B1=4194304=2^22. Under at most one mixed vertex below B0, each prefix component contains a distinct actual leaf; at most five pure leaves below B0 plus one mixed leaf give r<=6. D(B0,6)=50587/32000000. Exact rational tests:

* C+D(B0,6)<T(6). Therefore if there are NO mixed vertices <=B0, a<=5, all e parities and arbitrary high forest.
* C U(127)+D(B0,6)<T(17). Thus if at most one mixed vertex <=B0 and it is >=127, a<=16.
* The only possible mixed ordinary primes below 127 are 19,29,59,79,89,109. The prime 89 is impossible since 9|90. The mixed vertices 29,59 have single ordinary child 3; 109 has child 11, which has child 3. The smallest-child path therefore contains 3, then the listed mixed node (and 11 when needed). Replace the factor E(3) in C by (4/3)U(29), (4/3)U(59), or (4/3)(12/11)U(109), respectively. All three bounds after adding D are strictly below T(17). These branches have a<=16.
* Only low anchors 19 and 79 remain in the putative a>=17 case. Both are leaves. If a or e is odd, 3 divides the corresponding source, so it must be a source root and its path stops at 3. Replacing E(3) by 4/3 and adding at most U(19) bounds F(P) by (C/E(3))*(4/3)*U(19)+D<T(17). Thus a<=16 for either odd parity, with only the prefix sparsity assumption.

## M/C3. e=2 mod 4: exact finite covering certificate for the whole sparse-prefix class

Assume at most one mixed vertex in the FULL prefix p<=B1, e=2 mod4, a>=17. No mixed-vertex bound beyond B1. By M2 the unique possible low mixed anchor is 19 or 79. Since 5^2+1 divides 5^e+1, 13 is forced as a source root, with child 7. It cannot be used as an ordinary child anywhere else.

For each anchor, build all possible complete trees at labels p<=B1 whose vertices are ordinary primes and whose only allowed mixed vertex is the given anchor. Process p in increasing order. Factor p+1 exactly. Its ordinary children must have multiplicity one, be smaller valid trees, and have pairwise disjoint leaf sets. This is equivalent to disjoint vertex sets because a shared vertex forces a shared actual leaf. A complete subtree at p is uniquely determined by the ordinary factorization, and its ordinary leaves are nonempty. A tree's product is N/p where N=prod of the vertex smooth multipliers. Every possible actual prefix tree is included by induction on p. All low forests are exactly covered by collections of such trees with disjoint leaf sets, including the option to omit a leaf. Force 13 to be a root, remove its leaf set from all other trees. Any partial product >=2 can be discarded safely since adding vertices only increases it and (E) gives F(P)<2.

At B0 enumerate ALL eligible forests with F_B0<2. For a forest whose exact F_B0+D(B0,r)<T(17), the entire class of completions is already excluded. For the remaining forests extend the cutoff to B1 while keeping the low prefix fixed. High tree options may attach whole old components only (old frontier roots), must leave forced13 untouched, and may contain new pure leaves. The high ordinary nodes are all pure by the at-most-one-mixed-prefix hypothesis. Their complete trees were already constructed at B1; matching their low frontier tokens to the old roots and selecting disjoint token sets covers every extension. All old components must be retained, while new leaves are optional. A new tree ratio is the product only over its high vertices, so the existing low product is not counted twice.

Exact results (audit.py):

| allowed mixed anchor | forced source root | low trees | low forests | low survivors | high forests tested | high survivors |
|---|---:|---:|---:|---:|---:|---:|
|19|13|414|35086|35|3132|0|
|79|13|256|27990|0|0|0|

For anchor 19 the largest upper bound in the surviving high extensions is exactly

    3169176467503500963009207529063818373783 / 1584607690585620359812183922944000000000
    = 1.9999754427118013... < T(17)=1.999984741327352...

All earlier discarded low upper bounds are also strictly less than T(17), including the anchor 79 maximum. The high tail here includes every possible ordinary prime above B1, including any number of mixed vertices. Consequently a>=17 is impossible and **a<=16** for the stated sparse-prefix class e=2 mod4. The cutoffs control only the proof certificate, not an exponent search or a limit on high primes.

Combining M2 and M/C3: for e>=41 and at most one mixed vertex <=4194304, **a<=16 whenever a is odd, e is odd, or e=2 mod4**. This is independent of X, total number of mixed vertices above the cutoff, leaf count, branching, depth, and any upper bound on e. It excludes a full infinite structural region. Combining with the previously reported M/C X>=20 (and exact Y<=a) makes the region empty for original H2; that prior lower bound is not re-proved here. The direct a<=16 result does not depend on it. The even-a,e=4 mod8 residual has not been closed. In that case forced313->157->79 means anchor79. For diagnostic comparison, the same exact covering at forced313 has 44170 low forests, 25 low survivors, 2190 high forests, 659 high survivors. They are relaxed possibilities, not H2 solutions. No further finite cutoff enlargement is claimed as progress.

## M4. Global mixed-vertex-count corollaries

By the 5-adic valuation of (E), sum_{p in P}t_p=e-v5(2^a+1)>=e-2 using the inherited source cap. If e>=41 and at most one mixed vertex in the entire P, it has t>=39 and p>=2*5^39-1>B0; absence of all mixed vertices is incompatible with e>=41. M2 gives a<=5. This contradicts even the earlier K13 a>=14 and closes the entire class, all parities. In fact e>=6 already forces its label >=2*5^4-1=1249, but the stated corollary uses e>=41 and no new claim about smaller e.

If at most two mixed vertices in all P, some t>=20, so p>=2*5^20-1>B1. Hence at most one mixed vertex lies below B1 and the M3 parity cap applies. The remaining case a even,e=4 mod8 is open. No fixed total mixed count is required in M3 itself. This is a bound in particular classes, not a proof that any such sparsity hypothesis holds universally.

## C/P/O. Verification and limitations

Run `bash RUN.sh`, Python 3.10+ standard library. Main uses smallest-prime-factor array, exact rational tree ratios, leaf masks, and low frontier tokens. Independent verify.py uses an Eratosthenes byte sieve, trial division, full vertex sets, direct products of (p+1)/p, reverse leaf partitions, and high compatibility checked by equality of actual low vertex sets with unions of complete old components. All exact counts and maxima agree, including 174750 eligible ordinary p+1 factorizations and all listed low/high forests. Numeric checks cover the finite mathematical partition certificate, not unbounded exponents. Both include the diagnostic unresolved e=4 mod8 branch. Lean/lake unavailable; PurePrefixArithmetic.lean contains only uncompiled rational arithmetic candidates, no sorry/new axioms; no kernel acceptance or axiom audit. New K count zero. No proof of the H2 absolute bound or increase in estimated completion.

For bounded X: e bounded by prior theorem, but a-divergence in general prefixes with >=2 mixed low vertices or even-a e=4 mod8 remains open. For unbounded X: the same complete structural classes are eliminated without bounding X; no proof of uniform sparsity, and the same residuals remain open. In particular the conditional bound does not imply an unconditional a or X cap. Future work should use the exact two-source assignment/valuation equations on the unresolved classes rather than count more low prime exclusions.

No official assignment, lease, beat/note, submission or frequency changes. Current index/ledger retrieval failed with HTTP 429, so no GitHub write attempted on stale data; see PENDING_LEDGER.md and PENDING_INDEX.md for append-only recovery.
