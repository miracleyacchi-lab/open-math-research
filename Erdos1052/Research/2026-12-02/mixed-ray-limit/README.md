# Erdős 1052 — rational mixed unary rays in common-support limits

2026-12-02 JST. M = mathematical proof; C = exact finite certificate; O = open. **The original H2 absolute upper bound is not proved.** This report addresses the unbounded-transfer common-support limit from the previous common-prefix cover. It does not assume an upper bound on the original a,e,X, or on any original prime label. The new finite-state certificate excludes certain complete infinite-limit structures, not just finite ranges of a.

## 0. Provenance and verification limits

The live shared-ledger request returned HTTP 429 at the start of the turn. No further GitHub API requests or writes were made. Latest ledger/index and concurrent novelty could not be checked. Earlier confirmed blobs 712acf203d3d0911fb9752bed7880e770dab355e (ledger) and 9f2b67a992aa5ffe9f874c499fa78db58c0702fc (index) are not asserted current. Original pinned H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. The previous common_prefix_cover README was read, its eight SHA256SUMS entries checked, and RUN.sh re-executed successfully. Its finite-cover counts are prior results, not recounted. No change to official submission, assignment, lease, beat or note. No claim of literature-wide novelty.

## 1. Exact limit framework (M; earlier compactness mechanism)

For an original H2 solution, the actual equation is

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p.

Ordinary primes are primes different from 2 and 5. Every ordinary prime has exactly one supplier among the two sources and larger ordinary successors. The intrinsic downward edges are p -> q for ordinary prime divisors q of p+1. Each p+1 has the form 2^h 5^t prod(children), h>=1, t>=0; its ordinary factors occur once. A leaf has label 2^h5^t-1. A finite solution's ordinary support is downward closed with at most one parent per vertex. Passing to a diagonal subsequence of the memberships of every ordinary prime gives a countable limiting support S. It is downward closed, with squarefree ordinary successors and at most one parent. Each vertex has finitely many descendants because labels strictly decrease. Limit vertices may have parents escaping to infinity; we do NOT assume all limiting suppliers remain finite or all components reach actual sources.

For m>=2 choose one child at each internal vertex and partition into upward paths starting at leaves. Consecutive labels satisfy q-1>=2(p-1). The tail of one path above B=2^m contributes at most 2/B to the reciprocal sum if its leaf is <=B. There are at most (m+1)^2 such leaves. For larger leaves ell, use the path bound 2/(ell-1)<=4/(ell+1) and sum over all smooth labels ell+1=2^h5^t>B. As in common_prefix_cover, this gives

    sum_(p>B) 1/p <= [2(m+1)^2+8(m+1)+10]/2^m.

This bound also holds in the limit, by applying it to finite subsets of the tail. Thus the products F(S)=prod(1+1/p) commute with the pointwise-membership limit. If a_i->infinity and X_i->infinity, then e_i>=X_i->infinity, and exact balance forces F(S)=2. A finite nonempty downward-closed ordinary forest has F=2^H5^T/R where R is the product of its roots, coprime to 10 and >1. It cannot have F=2. The empty forest has F=1. Consequently S is infinite.

If X is bounded instead, take a constant-X subsequence. Earlier fixed-X finiteness gives bounded e, hence fixed e after another subsequence. Binary support D2 has rational limit 5^X/2^Y, and its total t remains bounded by X, so its limit has finitely many mixed vertices. That case uses the pure-ray argument below (prior single-ray mechanism). The new graph result addresses F(S)=2, especially unbounded t along the ray.

## 2. A complete reduction when there are finitely many leaves and one infinite component (M)

Suppose S has L<infinity leaves, one infinite connected component, and finitely many other (finite) connected components. The latter finiteness follows from L<infinity because every component has a leaf. The total number of branching vertices is <=L-1: for any finite subset of them take the union of their complete finite downward closures and apply the finite-tree leaf/branch counting identity. Thus only finitely many vertices have at least two children. An infinite connected component cannot have a maximal ancestor, since that ancestor's entire downward closure is finite. Follow the unique parent upwards and choose p0 past all branching vertices. Beyond p0 there is precisely one infinite unary ray

    p_(n+1)=M_(n+1)*p_n-1, M_j=2^h_j 5^t_j, h_j>=1,t_j>=0.

Every vertex of the component is either a descendant of p0 or a later vertex of the ray. Otherwise its undirected path to p0 would merge at a branching ancestor above p0. Let C be the union of the full downward closure of p0 and all finite components. It is finite and downward closed. Let R be the product of the roots of those finite components (empty product 1), H=sum_C h, T=sum_C t. Then

    F(C)=2^H5^T/(R*p0).

Write B_n=prod_(j=1)^n M_j with B_0=1. The recurrence and telescoping give exactly

    p_n/B_n = p0-sum_(j=1)^n 1/B_j,
    prod_(j=1)^n (1+1/p_j)=p0*B_n/p_n.

Let S0=sum_(j>=1)1/B_j and s_n=sum_(j>n)B_n/B_j. Since M_j>=2, 0<s_n<=1 and s_(n+1)=M_(n+1)*s_n-1. If F(S)=2, then

    p0-S0=2^(H-1)5^T/R,
    p_n=(A_n+r_n)/R,
    A_n=2^(H-1)5^T B_n,
    r_n=R*s_n.

Here H>=1, A_n is a positive integer with all prime factors in {2,5}. Hence r_n=R*p_n-A_n is an integer. If R=1, 0<r_n<=1 forces r_n=1 and every multiplier M=2. Then p_n=1+2^n(p0-1). Because p0 is an odd prime, taking n=ord_(p0)(2)>0 gives p0|p_n and p_n>p0, impossible. This excludes a connected infinite limit with finitely many leaves and product2, without any bound on charges, depth, or R beyond R=1 which means no other components.

For R>1, R is a squarefree product of ordinary primes. gcd(R,A_n)=1 implies 1<=r_n<R and gcd(r_n,R)=1. For n>=1, A_n is even, so r_n is odd. Thus

    r_(n+1)=M_(n+1)*r_n-R,
    R<M_(n+1)*r_n<2R,
    M_(n+1)<2R.                                                (1)

This is an exact finite-multiplier restriction on an arbitrary mixed ray, not an assumed cap on the valuations. In particular both h and t of all its sufficiently late vertices are bounded in terms of R, even if the sum of t diverges. A general rational target L leads to the same finite-state observation after clearing the 2,5 parts of the denominator of (p0-S0)=2^H5^T/(R L); if L has other prime factors the smoothness-based residue filter below needs corresponding changes. We use the full filter only for L=2.

## 3. Pure-ray exclusion for any rational target (M; independent rederivation of prior result)

If t is eventually zero, take a new starting vertex beyond the last mixed multiplier. For any rational F(S), the same telescoping shows that S0 is rational, say with denominator d. All tails s_n have denominator dividing d and lie in (0,1]. They therefore occupy finitely many states. With M=2^h, the condition 1<2^h*s_n<=2 uniquely determines h>=1. The deterministic state sequence is eventually periodic, hence so are the multipliers. Over a period the recurrence is p -> U p-V with U a positive power of 2. Modulo the prime at the start of a repeated period, this affine map is a permutation. Repetition returns to residue0 in finitely many steps, contradicting the primality of the strictly increasing later label. This argument allows arbitrary other finite components and any rational total target.

Consequently a one-infinite-component, finite-leaf limit at fixed X is impossible, and at unbounded X the remaining one-infinite-component finite-leaf case must have infinitely many positive-t vertices in the limit itself. Unbounded X along approximants alone does not guarantee this: charges could escape. This is a rederivation of the pure-ray obstruction, not a new count of closed original H2 branches.

## 4. All-length finite-state certificate for the mixed case (M/C)

For R>1 in (1), let A be any fixed finite set of ordinary anchor primes containing 3, and Q=prod_(ell in A)ell. Once the ray passes the anchors, every p_n and p_n+1 is coprime to Q: p_n is prime larger than all anchors, and p_n+1=M_n*p_(n-1) with ordinary prime predecessor also larger than them. In particular p_n=1 mod3, so M_n=2 mod3. Since A_n=R*p_n-r_n is 2,5-smooth, it too is coprime to Q. All sufficiently late ray states therefore lie in the following finite directed graph:

    state (r,x), 1<=r<R, r odd, gcd(r,R)=1,
         x in Z/QZ, gcd(x(x+1),Q)=gcd(R*x-r,Q)=1.
    edges for M=2^h5^t, h>=1,t>=0, 2<=M<2R, M=2 mod3:
         (r,x) -> (M*r-R, M*x-1 mod Q),
         provided 0<M*r-R<R and the target is a state.

Any actual infinite ray yields an infinite walk. A finite acyclic graph has no infinite walk. Thus a DAG certificate is sufficient to exclude the entire corresponding infinite-limit class; there is no search cutoff on ray length or on prime labels. One may first remove any remainder r without an infinite continuation in the graph of r alone, because the projection of a state walk would be such a continuation. The generator removes sinks with a queue until no more can be removed. The independent checker regenerates the multipliers using h+t odd, independently factors R and all successors, eliminates noncontinuing remainders by repeated fixed-point deletion, represents states by A modulo RQ, and tests acyclicity by deleting zero-indegree nodes. The representations are equivalent by A=R*x-r mod RQ. If a transition yields a cycle this is merely a necessary-condition survivor, not a proof of an infinite prime path. Even a periodic cycle of prime multipliers would eventually hit a composite for a particular actual starting prime. No inference from cycles to actual solutions is made.

For the finite-component root product R, its ordinary factors must be distinct and their complete finite downward closures pairwise disjoint, with squarefree ordinary successors and ratio <2. These necessary conditions can be decided by exhaustive exact trial division, because all descendants of roots <=R are smaller than R. An inadmissible R cannot occur. We tested EVERY odd R>1 coprime to 10 with R<=10000. For admissible R use anchors 3, then 3,7, then 3,7,11, then 3,7,11,13 until a DAG is verified. Results:

    R candidates: 3999; impossible closures: 3167; valid closures: 832.
    Anchor set        tested     excluded     states    edges
    3                     832          794       1312      1340
    3,7                    38           25       5787      4795
    3,7,11                 13           12      12786      9571
    3,7,11,13               1            1       5420      3812

The remainder graphs contain 1,630,382 states and 1,245,417 edges before pruning; 25,305 combined graph states and 19,518 edges across the stages. Thus all 832 admissible products are excluded. R=1 is excluded by the elementary argument. This proves that an infinite limit with F=2, finitely many leaves, and exactly one infinite component must have R>10000. There is no imposed upper bound on the h,t or number of vertices in the actual ray. The R<=10000 cutoff is on the product of roots of OTHER finite components of the limiting support; it is not a cap on original a or on all original roots. The theorem and graph construction are valid for arbitrary given R; the verification is complete only over the stated R range.

A diagnostic shows why the finite-graph rule is not automatically universal: R=1219=23*53 (an inadmissible root product, since both successors contain3) admits 240 states after sink deletion even with all four anchors. An explicit 60-edge cycle is retained and independently checked. This is not a genuine forest or prime-ray witness. We do not claim a general DAG theorem for arbitrary admissible R>10000 or that any such R actually yields an infinite ray.

## 5. Exhaustive remaining alternatives (O)

For a hypothetical divergent sequence, extract X constant or X->infinity. In the constant-X case e is fixed after subselection and the binary limiting product is rational with finitely many mixed vertices. If that limit has finitely many leaves it must have at least two infinite connected components, by the pure-ray result. This still permits multiple rays or infinitely many leaves.

In the unbounded-X case F(P_infty)=2. Either the limit has infinitely many leaves, it has at least two infinite connected components, or it has exactly one infinite component and finitely many leaves. In the last case the new theorem requires infinitely many mixed multipliers, finite-component root product R>10000, and each sufficiently late multiplier M<2R with an infinite walk in every finite anchor graph. These are exact necessary conditions. Neither the upper bound on R nor finiteness of leaves nor a single infinite component has been proved uniformly. In particular the argument does not close all fixed-X limits, all unbounded-X limits, or the incomparable solution antichain. No original H2 absolute bound or full original parity-branch exclusion is claimed. The new result is an exclusion of a precise type of infinite common-support limit that permits unbounded transfer.

## 6. Executed checks, reproducibility, sources

Python 3.10+ standard library only. Run `python audit.py > verification.json; python verify.py > independent.json; bash RUN.sh`. Both independent implementations reconstructed the same closure classifications, multiplier sets, projected remainder graph counts and state/edge counts for all stages; all terminal graphs acyclic. Main 2,295 integer/rational telescoping controls with possibly composite labels, independent 166 modular periodic-compositeness controls and 60 relaxed-cycle edge checks. These regressions are not used to infer the infinite mathematical identities. Full rows in verification.json; independent verifier does not import the generator. No Lean/lake executable in this runtime; new K=0, no axiom audit. No probabilistic primality assumptions.

Sources and scope: prior exact H2 parent and local common-prefix, packet-limit and unconditional-audit reports. The uniform tail mechanism is Graham-style path partition and the earlier saved proof. External context: https://www.erdosproblems.com/1052 (open); https://erdosproblemaday.com/report/1052 (fixed number of prime-power components finiteness, not a uniform bound); December 1 partial square/cube announcement https://vibemathlab.com/news/erdos-problem-1052-unitary-perfect-cube-case-lean-2026-12 (not independently built; not an input). The new proof uses only elementary arithmetic and graph theory. No prior unverified external proof is relied upon.
