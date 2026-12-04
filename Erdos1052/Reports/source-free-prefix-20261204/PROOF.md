# Erdős 1052 — source-free prefix through one million and an absolute next-prime bound

2026-12-04 JST. M: mathematical reductions. C: executed exact arithmetic certificates. O: original H2 remains open. No assumed uniform bound on a,e,X, leaves, exceptional vertices, ordinary prime sizes or number of high multipliers. Starting ledger blob 723e29cc89171aea4c36a3ff14478e4ccb1448fe.

## 1. Exact domain and prior proved inputs

Use the original H2, Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, whose exact definition is saved at [target_H2.txt](../../Research/legacy/phase9/target_H2.txt), blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Restrict this report to odd e>=41. The exact equation is
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p,
where P is a finite set of distinct ordinary primes other than 2,5. Unique ordinary supply implies that every ordinary prime occurs exactly once among the sources and successors. Ordinary edges run from a parent p to each child q dividing p+1; q<p. Each ordinary vertex has at most one ordinary parent; complete descendant trees are disjoint for distinct source roots. Write h_p=v2(p+1), w_p=v5(p+1), F(A)=prod_{p in A}(p+1)/p.

Since e is odd, 3 is a five-source root and no ordinary parent can supply it. In particular every other ordinary label is 1 mod6, and h_p+w_p is odd by the tree equation mod3. As established in the preceding work, a=2s with s odd: odd a repeats 3, and 4|a would make the 5-free binary source 2 mod3 despite all its ordinary factors being 1 mod3. The mandatory parent 103 of 13 excludes 3|s, since 13 divides 2^6+1. Also 5|s would force 41 from 2^10+1, then a second supply of 3 from 41+1. Thus gcd(s,15)=1. The original H2 odd-e filters imply e not divisible by 3,5,7,13,19,29,31,37,11497,18013,11071. An additional known necessary condition follows without any prime-size cap: every prime divisor q of e is 1 mod3. Indeed q!=3, and (5^q+1)/6 is odd, coprime to 5, congruent to q mod3 by binomial expansion of (-1+6)^q. Its ordinary prime factors occur in 5^e+1 and hence are 1 mod3; none is 3 because q!=3. Their product is 1 mod3.

The [preceding first-high frontier proof](../first-high-frontier-20261204/PROOF.md), blob 866c43f0eda8c749c4de67682592f24216b526d2, established mandatory small blocks and the exhaustive alternative that 61 has parent 487 or1951. Both cannot occur by unique supply. Its omission certificates in the 1951 branch also force the expanded blocks below. The prior 2917 result follows from its exact successor factorization 2918=2*1459. This report uses those proved results, not any assumed finite support or older conditional 68-label set.

Write blocks upwards, child to parent. In the 487 branch the starting blocks are:
(31,61,487), (19,37,73), (7,13,103), (79,157,313), (199,397), (127), (499).
In the 1951 branch use:
(31,61,1951), (19,37,73,1459,2917), (7,13,103,823), (79,157,313,2503), (199,397), (127,2539), (499,997,1993), (1249), (1279), (1999), (4999), (5119), (8191).
All the displayed labels are mandatory in their indicated branch. Their parent locks follow from the actual prime factors of the successor integers. Other labels are NOT assumed absent, except the opposite parent of 61. The starting mandatory ordinary count excluding 3 is respectively 16 and 29.

## 2. Complete low-prefix tree packing without a global cutoff

Let B=100000 and D=1000000 in the 1951 branch. Construct G[p], the complete ordinary descendant tree of every admissible prime p<=D, in increasing prime order. All primes are obtained by an exact sieve, independently cross-checked against the smallest-prime-factor table. Factor p+1 exactly and reject p if an ordinary child occurs with multiplicity >1, has already been ruled inadmissible, has a different locked parent, or if two child trees overlap. Reject 487 and labels not 1 mod6. Passing these checks is only a necessary condition, not proof of compatibility with both sources. The induction on p proves every actual label <=D has its complete actual tree in G. There is no assumption on labels above D.

The actual prefix A=P intersect [7,B] is downward closed. Its components are complete trees G[p] for disjoint root labels p<=B. Two complete trees intersect if and only if they share a leaf, since any common vertex has a terminal descendant. Consequently partitioning the actual set of leaves into masks of candidate trees covers all actual prefixes. For each mandatory label r, a prefix component sharing any leaf with G[r] must contain r. This condition is necessary because r itself is in the prefix and all ordinary parents are unique. Unused optional leaves may be skipped. These mask constraints are sufficient for the relaxed packing used here, and do not claim completion to an exact solution.

For each candidate low root q let m(q) be the least eligible ordinary parent in (B,D] with q among its children, or D+1 if there is no such parent. Any actual first outside parent has label at least m(q); the parent need not exist if q is a true root. Along an ascending path starting at r each next label is at least 2r-1; telescoping gives product bound (r+1)/(r-1). Thus the high tail attached to q costs at most (m(q)+1)/(m(q)-1), including the case of no parent. This upper envelope covers all labels beyond D, regardless of their number or size.

Every vertex outside A lies on an upward path from a first outside parent of a low root or from a true leaf above B. Allow overlapping paths; multiplying the separate upper bounds only overestimates. Every high leaf has distinct smooth multiplier M=2^h5^w with h>=1,w>=0,h+w odd. For h<=H,w<=W enumerate all such leaf labels M-1>B; use only sound compositeness rejections by small trial divisors and strong Miller-Rabin failure. Passing a test is not used to assert primality. Each omitted pair outside this rectangle has log path cost at most 2/(M-2)<=3/M. Its full geometric sum is bounded by
eta(H,W)=3*(5/(4*2^H)+1/(4*5^W)).
The omitted contribution is therefore at most exp(eta)<=1/(1-eta). For the first enumeration use H=24,W=12. The complete upper envelope of a prefix with roots R is
U(R)=prod_{q in R}[F(G[q])*(m(q)+1)/(m(q)-1)] times the above high-leaf product and geometric tail.
All factors and comparisons use rational arithmetic.

A mandatory set K gives a>=2+sum_{p in K}h_p from the two-adic balance (3 alone costs two units). Hence actual F(P minus {3}) is at least
L(K)=(3/2)/[(1+2^(-2-sum h_p))(1+5^-41)].
For each optional p<=B, compute the maximal U(R) with p omitted: exclude all candidate trees containing p, maximize by the disjoint leaf-mask recurrence. If the maximum is less than L(K), p must occur. This procedure adds 2557,5077,5113 in the 1951 branch. Their three outward-rounded upper bounds on the scale 10^15 are respectively 1499414319266565,1499967976986491,1499933219916421. The forced starting dyadic lower bound was 95; after including them a>=98. Factorizations force the upward edges 1279->2557->5113 and 2539->5077. No assertion that these are historically new mandatory primes; they have been independently established in the present proof.

## 3. Absolute bound on the next prime in the 1951 branch

The complete eligibility table at D has 115 labels, of which 60 are <=B and 20 are possible leaves in that prefix. The full packing recursion now keeps each possible root tuple, not just the maximum per mask. It rejects an intermediate product >=3/2 by monotonicity, or a branch whose current weighted product times the optimal remaining mask bound and full high-leaf tail is below L(K). At every surviving terminal the actual prefix product f is <L(K). Thus all actual prefixes are covered, including every possible completion beyond B. There are exactly 10638 relaxed terminal root tuples passing these particular necessary tests; they are not actual solutions, and we have NOT checked every other necessary condition on them. Independent recursion using the greatest rather than least leaf first gives the same count, maximizing f, maximizing root count and maximizing tuple. Forward 40330 visited nodes,9737 gap rejections,18 overshoots; reverse 47404 nodes,15107 gap rejections,28 overshoots. Both have 10638 terminals.

The maximum f is exactly
531691198313966349161522824112137830400000000000000000000000000000000000000000000/
354461204559353894430996367517013763670727062380893339788140441670977057594091719.
It is <1.499998283239304 and strictly below L(K), and the root count is <=20. Therefore a next ordinary prime r>B necessarily exists. Put gamma=(L(K)-f_max)/L(K)>0; gamma>1144507131/10^15 by exact comparison. If every omitted label is >=t, the full logarithmic tail is at most
J(t)=40/(t-1)+sum_{ell>=t in retained high-leaf rectangle}2/(ell-1)+eta(40,25).
The first term covers at most 20 upward paths from first outside parents, all starting at least t; the other terms cover all high-leaf paths. This bound uses no cardinality cap on high vertices. The rectangle now has H=40,W=25, with 62 retained labels >B. It contains every prime leaf within it; outside it all contributions are bounded by the geometric term. If J(t)<gamma, then log(F(P minus {3})/F(A))<gamma<=log(L(K)/F(A)), contradiction. The latter inequality follows from log(L/f)>=1-f/L, f<=f_max. Exact bisection of the decreasing upper envelope gives t=36199498 with J(t)<gamma<=J(t-1); the upper rounding of J(t)*10^15 is 1144507117. Hence **100000<r<=36199497** in the entire 1951 branch of the original odd-e H2. This is an absolute bound on the least next label, not on the largest prime, and it does not require knowing a or e. The two numerical cutoffs B,D are computational devices whose complements have been bounded. No claim that iterating this method necessarily terminates. An exploratory full-prefix enumeration at B=10^6 timed out and is not used in this result.

## 4. Actual source-root exclusion through one million, both odd-e branches

Construct G through C=2000000 for each of the two proved branches, using the starting locks. The 1951 proof additionally incorporates the mandatory set just established. The tables contain respectively 256 and 139 eligible ordinary primes, of which 201 and 115 are <=10^6. Every actual ordinary prime in the range must be included; no claim that all eligible primes can coexist.

For each eligible p<=10^6, a binary source root requires ord_p(2)=4d with d odd and d|s; a five-source root requires ord_p(5)=2d with d odd and d|e. These are exact consequences of a=2s and odd e and the cyclic subgroup generated by the base. For any such d, all ordinary factors of 2^(2d)+1 or 5^d+1 respectively must themselves be source roots (odd-multiple divisibility). This is a condition on ALL actual exponents divisible by d, not a check only at a=2d or e=d. The audit computes and verifies every order by factoring p-1 and testing the minimality condition modulo p. For each candidate d it finds one of the following sufficient rejection certificates:
* d contains a forbidden divisor of s or e;
* in the five case d has a prime divisor not 1 mod3;
* d is divisible by 83 or80923, whose binary-source paths below force a second supply of 3;
* a certified ordinary prime r<=C dividing the corresponding source integer is ineligible in G (the exact hereditary rejection above).
Other possible rejection rules (locked root, shared descendant, mandatory conflict) are implemented but not required in the final output. Ineligible witnesses are checked by direct modular powering, not just a presumed equality of orders. No search cutoff on actual a or e.

The two explicit prime paths are:
d=83: 13063537 -> 6531769 -> 23 -> 3;
d=80923: 12469586917 -> 1888759 -> 23 -> 3.
For each, verify the initial prime r by exact trial division through sqrt(r), pow(2,2*d,r)=r-1, and divisibility of each successor by the next prime (all checked prime). These are sufficient certificates; the rest of the source factorization need not be known. The initial large prime labels are not presumed prime merely because they are pseudoprimes. Since 3 already comes from the odd five source, both paths are contradictions whenever the indicated odd divisor divides s. The first path recovers an older 83 obstruction; the second supplies a direct 80923 certificate. No literature-wide or archive-wide priority claim.

Candidate counts and actual rejections:
487 branch, base2: 61, all rejected (49 forbidden divisor, 10 ineligible factor, 2 explicit path).
487 branch, base5: 45, all rejected (39 forbidden divisor, 6 mod3 restriction).
1951 branch, base2: 36, all rejected (29 forbidden divisor, 6 ineligible factor, 1 explicit path).
1951 branch, base5: 23, all rejected (19 forbidden divisor, 4 mod3 restriction).
Thus **neither actual source can have an ordinary prime divisor <=1000000 other than 3**, for EVERY exact odd-e H2 solution. Every ordinary label other than 3 up to this cutoff must have an ordinary parent. This includes the formerly unresolved candidate 971077 for the binary source (d=80923) and 255847 for the five source (d=42641, a prime 2 mod3). This is stronger source compatibility information, not an upper bound on a, e or all primes.

## 5. Reproduction, dependencies, limits

Run audit.py with Python standard library. It prints the detailed JSON; verification.json is the compact key-sorted encoding of the actual output. To compare:
    python audit.py > /tmp/erdos-source-free.json
    python -c 'import json; a=json.load(open("/tmp/erdos-source-free.json")); b=json.load(open("verification.json")); assert a==b'
Two complete local runs of audit.py produced byte-identical pretty-printed output. Compact output SHA256 ce4eefdfddc2dc58f62d22600c2d7d6e6cff447c915be6d3fc77029c9980961e, Git blob e124a68971880505981d9d96a5a97e795f399289. Executed audit.py SHA256 43d2c25c73b74584022966106d9a17e31f631bd0bfef8cc6cd87b8a1173964c5, blob 3b1461d617ad914895bbd5a0c19303a258801ece. Both files are read back at those exact blobs. Small prime sieve comparison and least/greatest-leaf enumerations are separate internal checks, not two unrelated end-to-end proofs. An exploratory order filter mistakenly tested the parity in the wrong direction; it was corrected before any final certificate, and the retained script explicitly checks odd d and exact modular order minimality. The exploratory 10^6 prefix enumeration did not finish and is not claimed complete.

Prior research checked in this session: latest ledger, the complete first-high frontier proof/code/result (local retained verify.py and verification.json), previous small-multiplier proof and source constraints, original global-followup forcing, theta-branch forcing, reserved-path and collision examples, conditional prefix-tree and cross-source reports. These are the relevant sources; not an exhaustive line-by-line reproof of every historical file. Public original problem: https://www.erdosproblems.com/1052 still lists it open; the known fixed-component finiteness result does not give a uniform component bound. No new transcendence theorem is invoked. Lean/lake absent locally, no new Lean kernel acceptance or axiom audit. No official submission or assignment change. The two absolute results are the complete exclusion of low true source roots and the finite bound on the least next ordinary prime in the 1951 alternative. Neither establishes a uniform bound on all ordinary labels, the number of vertices, a, e or X. The original H2 and #1052 remain OPEN. The needed next step is to combine the bounded next-label possibilities with actual source constraints and a uniform argument for the still unrestricted tail, not assume that a finite branching process terminates.
