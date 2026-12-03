# Erdős 1052 — finite common-prefix cover for arbitrary solution families

2026-12-02 JST. M = mathematical proof; C = exact finite regressions; O = open. **No unconditional bound on a is obtained.** This addresses the inclusion-free case in the previous support-extension report. It gives an all-exponent finite cover and a bound on the size of a family with bounded intersection multiplicity. It does not assume fixed X or e. It is a quantitative consequence of the earlier compactness method; no claim of historical novelty or of a new disjoint H2 parity exclusion is made.

## 0. Provenance and exact setting

The first attempt to read the live shared research index returned HTTP 429 (fail-fast network). Following the previous non-destructive policy, no further GitHub API calls/writes. The latest ledger and concurrent-research novelty could not be verified. Last earlier recorded index/ledger blobs 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and 712acf203d3d0911fb9752bed7880e770dab355e are not asserted current. The pinned target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 remain unchanged. Verified all 8+6+6 entries of support_extension, packet_limit and unconditional_audit SHA256SUMS; reran support_extension/RUN.sh with success. Those counts are not new results. No change to official submission, assignment, lease or note.

Consider actual positive exact balances, in particular any original H2 solution,

    n=2^a 5^e prod_(p in P) p,
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2n,

where a,e>=1 and P consists of distinct ordinary primes other than 2,5. By comparing ordinary prime valuations, each ordinary prime has exactly one supplier, either one of the two sources or the successor p+1 of a larger prime. Hence P forms two disjoint complete ordinary-prime forests, with h(p)=v2(p+1)>=1, t(p)=v5(p+1)>=0 and p+1=2^h 5^t prod(children). Comparing the 2-valuation also gives sum_P h(p)=a (the five source has v2=1 in the original H2 because 5^e+1=2 mod4). Consequently |P|<=a. All the present theorems hold without the other congruence filters of H2. No upper bound on any parameter is assumed.

## 1. Uniform separation for bounded-length products (M)

For N>=1 and any list of at most N integers q>=2, put F=prod(1+1/q), and suppose F<2. Then

    2-F >= delta_N = 1/[2(5N)^(2^N-1)].                         (1)

This includes the empty list. Sort q increasingly and write F_j for the first j factors and D_j for their denominator product (unreduced), with F_0=D_0=1. Since F_j<2, 2-F_j>=1/D_j. If a next q satisfies q>N+4N D_j, then the sum of the reciprocals of the remaining factors is at most N/q<1. The product of these factors is <=1/(1-N/q): apply prod(1-x)>=1-sum x to 1/(1+1/q_i)>=1-1/q_i. Therefore

    F-F_j <= F_j N/(q-N)< 1/(2D_j),
    2-F>1/(2D_j).

If this first large-next-factor case never occurs, then each next q<=N+4N D_j<=5N D_j, so D_(j+1)<=5N D_j^2. Thus D_j<=(5N)^(2^j-1) up to the first large-next-factor step, or until the list ends. In the latter case the rational denominator bound gives 2-F>=1/D_j. Both cases yield (1). No primality or analytic approximation is used. In particular the argument is uniform over arbitrarily large component labels.

## 2. All-size tail bound (M, rederivation of existing mechanism)

For integer m>=2, put B=2^m. Each forest has leaves ell=2^h5^t-1; choose one child of every nonleaf, partitioning the whole ordinary support into disjoint upward paths starting at leaves. Along a path q-1>=2(p-1) for consecutive vertices p,q. Consequently the reciprocal sum of the path beginning at p is <=2/(p-1). For the portion above B of a path with leaf <=B, this is <=2/B (the first odd label above B is >=B+1). There are at most (m+1)^2 leaves <=B, because their smooth labels 2^h5^t<=B+1<2^(m+1) and distinct leaves give distinct pairs (h,t).

For a leaf ell>B, 2/(ell-1)<=4/(2^h5^t). Sum this over all h>=1,t>=0 with 2^h5^t>B, including composite labels. For each t with 2*5^t<=B the sum over h is <=8/B. There are at most m+1 such t. At the first t0 with 2*5^t0>B the remaining sum over all t>=t0,h>=1 equals 5/5^t0<10/B. Therefore

    sum_(p in P,p>B) 1/p <= [2(m+1)^2+8(m+1)+10]/B.          (2)

No upper limit on prime size, branching, h,t or depth. This is a rederivation of the already known summable tail, not counted as a new tail theorem. Including the prime-power components 2^a and 5^e when greater than B adds at most 2/B. Put

    C(m)=2(m+1)^2+8(m+1)+12.

For the product over all prime-power components <=B, denoted L, exact balance gives L times the omitted product=2. If a>m, the omitted product is strictly >1, so L<2. From (2) and the elementary product estimate, whenever C(m)/B<1 we get

    2-L <= 2 C(m)/2^m.                                      (3)

## 3. Uniform finite cover by shared ordinary primes (M)

Given ANY integer K>=0, set N=K+1, D=(5N)^(2^N-1) and choose the least integer m>=max(2,bitlength(D)) with

    4 D C(m) < 2^m.                                         (4)

Such m exists effectively because exponentials dominate polynomials. Every actual solution with a>m contains at least K+1 ordinary primes <=2^m. Indeed, if its low ordinary prime count were <=K, the low prime-power list would have length <=K+1: the binary component is omitted, and there is at most one five-power component. By (1) its gap from 2 would be >=1/(2D), while (3),(4) force the gap to be strictly smaller. Contradiction. This gives a uniform finite cover of all large-a solutions by the finite list of their possible K+1 element low ordinary subsets. This is not an upper bound on a, and no claim that this finite cover can be enumerated efficiently is made.

Now take ANY family of pairwise distinct genuine solutions, and let r>=2. Suppose no r distinct members of this family share more than K ordinary primes. For each member with a>m, choose its K+1 smallest ordinary primes. These lie in [3,2^m] and exclude 5. If any one subset is chosen by r members, they violate the intersection assumption. Thus the number of members with a>m is at most

    (r-1) binomial(2^m,K+1).                                 (5)

The binomial coefficient safely overcounts prime subsets by arbitrary integer subsets. This statement applies to mutually incomparable binary exponents, changing dyadic valuations, differing e and X, and supports with no containment whatsoever. It is a cardinality upper bound for a family under the stated intersection hypothesis, NOT a numerical upper bound on the individual a in such a family.

For a<=m, |P|<=m and the number of prime-power components of n is <=N'=m+2. There is an elementary uniform bound for n in this part: sort the full prime-power list. Before the final factor, F_j<2 and 2-F_j>=1/D_j. Since the remaining factors must raise F_j to exactly 2, the tail product bound used in section 1 gives q<=N'+2N'D_j<=3N'D_j for the next component (if q<=N', the same inequality holds automatically). Thus D_(j+1)<=3N'D_j^2. At the end

    n<= (3(m+2))^(2^(m+2)-1).                               (6)

Combining (5),(6) yields an explicit upper bound on the cardinality of ANY family with r-wise common ordinary-prime count <=K, even if that family includes small a. No existence of an efficient enumeration of all large members is asserted; a cardinality bound alone does not give an effective cap on their individual numerical sizes.

### Consequences for all divergent families

Every infinite family of actual solutions has infinitely many members with a>m for any fixed m, by (6). By the finite cover, for every K there exists a fixed set of K+1 ordinary primes, all <=2^m(K), shared by infinitely many members. The shared set can be replaced by its complete downward closure; all its ordinary children occur in every one of those members. This is compatible with taking the earlier pointwise support limit, but gives explicit cutoffs and finite family-size bounds without fixing X/e or assuming inclusion. Iterative subsequence selection yields the existing infinite common-prefix limit picture. It does NOT show that the infinite shared labels have a common finite source, that roots stay bounded, or that all sufficiently large solutions are nested. In particular the present argument cannot infer divisibility of the exponent from common internal primes. An ordinary p may be supplied by different larger parents in different solutions.

The result covers the bounded-overlap possibility for arbitrary exponent/support antichains, but the hypothesis of bounded overlap for all H2 is itself unproved. In the fixed-X case, even when distinct a_i have pairwise bounded gcd, their binary forests can share growing descendant subforests. The previous gcd/source-order facts do not bound the number of these shared descendants. In the unbounded-X case the same issue remains on the two-source union. Therefore the new upper bound on families is not an unconditional upper bound on a. No progress percentage or completed H2 branch count is asserted.

## 4. Verification and limitations

Run `python audit.py > verification.json; python verify.py > independent.json; bash RUN.sh`. Python 3.10+ standard library. Primary: 9387 finite small-list products below2, 1000 seeded larger-list products, 159 geometric tails, 13 exact cutoffs, and 3 actual known unitary-perfect numbers with 5-exponent <41. Independent: 20933 distinct small-list products below2, h-first instead of t-first tail sums, denominator recurrence instead of exponent formula, and independent trial-division checks of the 3 controls. They check the explicit rational inequalities; the universal proof is in sections 1–3, not extrapolation from computation. No actual H2 solution found or assumed. No Lean/lake executable, no kernel acceptance or axiom audit, K increment0. Prior support-extension code was replayed, but its mathematical conclusions not recounted. Exploratory odd binary-source checks for odd primes q<=101 found a 3-supply conflict in each tested q, but no general argument was found; this exploratory calculation is not used, not a claimed finite-exclusion result. No use of the recent cube-case result for e>=41.

Sources: original statement https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 (both still list it open on retrieval); Graham, *Unitary Perfect Numbers with Squarefree Odd Part* (1989) for the background chain method (the elementary tail used here is proved above, and Graham's squarefree theorem is not applied to the 5^e case); the locally preserved preceding support_extension, packet_limit, unconditional_audit proofs. Latest shared ledger inaccessible, all append-only updates pending. Original H2 absolute cap remains O. A new mechanism bounding recurrent common descendant support or proving impossibility of the unrestricted rational forest limit is required; another larger cutoff alone is insufficient.
