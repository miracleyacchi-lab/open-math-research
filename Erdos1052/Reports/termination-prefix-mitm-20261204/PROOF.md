# Erdős 1052 — certified million-prefix meet-in-the-middle, projection pruning, and the remaining infinite-branch obstruction

2026-12-04 JST. M: elementary mathematical reductions. C: executed exact arithmetic certificates. O: original H2 and the exclusion of all infinite branches remain OPEN. No claimed unconditional upper bound on a,e,X, total leaves or exceptional vertices. No formal submission or role change.

## 1. Setting, prior inputs, and exact scope

The original target is Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, saved at ../../Research/legacy/phase9/target_H2.txt (blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623). Use the actual balance E:
    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P is a finite set of distinct ordinary primes other than 2,5. In the odd-e H2 branch, 3 is the isolated five-source leaf and every other ordinary label is 1 mod6. Ordinary supply is unique and each ordinary parent exceeds its child. Write h_p=v2(p+1),w_p=v5(p+1),F(S)=prod_(p in S)(p+1)/p. Then a=2s with s odd, gcd(s,15)=1. We use the proved alternative parent(61)=487 or1951, and in this computational certificate restrict to the 1951 alternative (487 absent).

Starting ledger blob bbf39435c5eb105f6b4b107fed910e1f316d35c3. Read the prior [source-free-prefix proof](../source-free-prefix-20261204/PROOF.md), exact prior executable audit.py blob 3b1461d617ad914895bbd5a0c19303a258801ece and output, [first-high frontier proof](../first-high-frontier-20261204/PROOF.md), the archived BOTH_FORESTS_COMPACTNESS and its audit, UNIFORM_TAIL_SEMANTIC_AUDIT, prior_notes/multiple_rays, reverse-ray-rigidity, unconditional-audit, affine-ray-separation, adaptive-alphabet, support-cuts/TWO_STEP_CUT, and the concurrent large-target-balance/README.md (blob c1affef587d664eb59f29fb3d5fde5711c493382). The earlier uniform all-size tail, one-ray irrationality, conditional alphabet and word-program finiteness are inherited, not new. These are relevant original proofs and audits, not an exhaustive fresh reproof of all archived files.

The 32 previously mandatory ordinary labels (excluding 3) are taken from the source-free-prefix proof. They give a>=98, and e>=41 is original H2. Put
    T=3/2, L=T/[(1+2^-98)(1+5^-41)].
Every exact solution in this branch satisfies L<=F(P minus {3})<T.
The preceding work proved that no ordinary label <=10^6 other than 3 is a true source root in E and bounded the next prime above10^5 by 36199497; it left the complete prefix enumeration at 10^6 unfinished due to runtime. The present proof completes that enumeration with a different algorithm. No claim of new mandatory labels at this scale.

## 2. Complete million-prefix packing and all-size upper envelope

Set B=1000000,C=2000000. The pinned prior audit builds G[p], the complete descendant tree for every eligible ordinary prime p<=C, by a verified exact prime sieve, exact successor factorization, squarefree/unique ordinary supply, disjoint child trees and the proved mandatory parent locks of the 1951 branch. Thus every true ordinary vertex in this range is in G. This is a finite prefix calculation and does not impose a prime cutoff on E. There are 139 eligible roots through C and 115 through B.

For each mandatory label r<=B, a prefix component whose leaf mask intersects G[r]'s leaf mask must contain r, by uniqueness of the ascending path above the intersecting leaf. Filter the 115 candidate prefix roots with this necessary condition, leaving 84. For any actual prefix A=P intersect [7,B], its maximal ordinary roots form a disjoint packing of the complete trees of these roots. Two complete trees intersect iff they share a terminal leaf, so leaf masks encode the disjointness exactly. Every mandatory leaf must be covered, optional leaves may be omitted. These conditions describe a relaxation, not an exact solution of E.

For each low candidate root q let m(q) be the smallest eligible parent >B through C, or C+1 if no eligible such parent exists. Every actual parent above B is >=m(q). The full upward path starting at r has product <=(r+1)/(r-1), since subsequent labels are at least 2r-1; telescope the minimal chain 1+2^j(r-1). Every high vertex belongs to at least one such path from a first high parent of a low root or a true high leaf. Allowing overlapping paths and absent paths only increases the envelope.

A high leaf ell=2^h5^w-1 has h>=1,w>=0,h+w odd. Use the sound primality-rejection filter of the pinned prior audit in rectangle h<=H=32,w<=W=18. There are 43 retained high-leaf labels; composites passing the tests may remain. Outside the rectangle the sum of log path contributions is at most
    eta(H,W)=3*(5/(4*2^H)+1/(4*5^W)),
by log((ell+1)/(ell-1))<=2/(ell-1)<=3/(ell+1) and summing the two full geometric tails. Thus a fixed rational upper envelope for the high leaves is
    V=prod_retained_high_leaves (ell+1)/(ell-1)/(1-eta).
For each candidate component root q use f_q=F(G[q]), u_q=f_q*(m(q)+1)/(m(q)-1). An actual prefix with roots R must satisfy the two relaxed inequalities
    prod_R f_q < T,              V prod_R u_q >= L.             (A)
No bound on the number or labels of the vertices above B is used here. In particular the true-parent requirement for all low roots cannot justify removing the option of a parent >C. This certificate does not silently replace that requirement with the assumption that all parents occur by C.

## 3. Exact meet-in-the-middle count and rigorous rounding

Construct the graph of intersecting candidate leaf masks; their union has 23 connected leaf components. Every candidate tree belongs to exactly one such component. Enumerate all disjoint packings in each component by choosing the least uncovered leaf, either omitting it when optional or choosing a tree covering it. The independent run uses the greatest uncovered leaf. Thus every actual prefix packing is covered once, and the component lists form an exact Cartesian product. Their sorted cardinalities are
    1,1,1,1,1,2,2,2,2,2,3,3,3,3,4,4,5,6,7,7,10,11,41.
The product is 274946918400. Balance the lists into two halves of cardinalities 495936 and 554400.

All logarithms are bounded by rational arithmetic, never decided using floating point. At x in [1,2], t=(x-1)/(x+1), sum the positive series
    log x=2 sum_(k>=0) t^(2k+1)/(2k+1).
After n terms the omitted tail is <=2*t^(2n+1)/[(2n+1)(1-t^2)]. Stop when the tail times Q=10^30 is <1. Round the partial sum down and the sum plus remainder up at scale Q. Sum the resulting integer bounds for component factors, continuation factors, V, log T and log L. For the logarithm of L subtract upper/lower bounds in the appropriate direction.

For each row of each half use lower/upper log f, lower/upper log u and the component root count. The outer pair tests are
    fL_low+fR_low < (log T)_up,
    uL_up+uR_up >= (log L)_low - (log V)_up.
They contain every exact pair satisfying (A). The inner tests reverse the rounding directions and imply (A). Sorting one half by one inequality and sweeping the other, a Fenwick tree over the second coordinate counts pairs, maximizes upper log f and root count, and marks every half-row with at least one compatible partner. Independent sweep exchanges the two coordinates and the halves. The final inner and outer counts are both 124674546. Since the inner set is contained in the actual (A) set and that set in the outer set, all three coincide exactly. The result is an exact count of packings satisfying this RELAXATION, not a count of exact solutions.

In this entire branch of actual E, for A=P intersect [7,B],
    #Roots(A)<=24,
    log F(A) <= 405465108107481564731135237170 / 10^30,
    log L >= 405465108108164381978013115438 / 10^30.
Consequently log(L/F(A)) >= gamma=682817246877878268/10^30>0. The full mandatory intersection of retained labels through B is exactly the previous 32 labels. This is a valid absolute bound on the low prefix, not on the whole support.

The next prime r=min(P above B) must exist. If r>=z, every omitted label is >=z; the full logarithmic tail is bounded by
    J(z)=48/(z-1)+sum_(retained high leaf ell>=z)2/(ell-1)+eta(60,40).
The first term covers at most 24 paths starting at the first high parent of a low root; the other terms cover all possible new high leaves, including the outside-rectangle geometric tail. There are 108 retained high leaf labels in the enlarged rectangle, with no assertion all are prime. Integer/rational bisection proves J(77739108093771)<gamma<=J(77739108093770). Hence
    **1000000 < min(P above1000000) <=77739108093770.**
This is a new explicit finite interval for a later next prime, not a bound on the maximum prime or an improvement of the earlier bound for min(P above100000).

## 4. Exact projection onto the previous branches

A half-row determines the set of its labels <=100000. Group the half-rows by this exact projection bitmask. Within each group retain only nondominated pairs (lower log f, upper log u): a smaller first coordinate and larger second coordinate can only help both outer inequalities. Sort by increasing first coordinate and keep strictly increasing second coordinates. For two signature groups, scan their nondominated lists with a monotone two-pointer search. This determines whether at least one pair satisfies the outer tests, without enumerating 124 million accepted pairs individually. Since the exact inner/outer pair counts agreed, there is no rounding ambiguity. Distinct half masks have disjoint label domains (because the leaf components are disjoint), so the union signature uniquely identifies a prefix.

Exactly 2980 distinct projections survive. Every one was checked separately using exact Fraction arithmetic against the preceding source-free-prefix proof's 100000-cutoff envelope, and all 2980 are among its 10638 prior relaxed prefixes. Thus at least 7658 of those old prefixes are now excluded: a reduction of about 71.99%. The maximal old prefix product and its root cap 20 are unchanged, so the bound 36199497 for the earlier next prime is unchanged. This matters: we do not treat the count reduction as a proof of a uniform maximal-label bound. The common mandatory set is unchanged. The 2980 prefixes need not admit any actual completion. No global finiteness or infinite-branch exclusion is obtained by this finite projection.

## 5. Why direct small-source tests cannot prove termination by themselves

A separate elementary obstruction, no assumptions about unknown solutions: for every finite prime bound B0 and desired valuation precision k, there exist arbitrarily large distinct primes s,e satisfying all the displayed odd-e H2 exponent congruence restrictions, gcd(s,15)=1, s=1 mod8, e=1 mod6, such that for every prime p<=B0 the source valuations, up to precision k, equal those of the base pair (a,e)=(2,1).

Choose an integer L0 divisible by every phi(p^k) for p<=B0, and also by 8,6,20 and every 2d used in the original odd-e filters. For instance a suitable lcm of integers through a finite bound works. There are infinitely many primes 1 mod L0: elementary proof for L0>=2, take n divisible by L0 and by every prime up to an arbitrary threshold X; make n large so Phi_L0(n)>1. Its constant coefficient is 1, so any prime r dividing it is coprime to n, hence r does not divide L0 and r>X. The polynomial x^L0-1 is separable mod r; its factorization into cyclotomic factors implies that n has exact order L0 modulo r (otherwise n belongs to a factor for a proper divisor, contradicting separability). Thus r=1 mod L0. This gives primes beyond every X without needing an unproved prime-generating conjecture.

Choose distinct such primes s,e exceeding B0 and every forbidden divisor of the exponents (in particular >18013 and41), and take a=2s. Then v2(a)=1, odd e is1 mod6, e mod2d=1 !=d for each forbidden d, and none of the listed forbidden l divides e. The other displayed a congruences excluded odd residues and hence hold for even a. The known additional conditions on exponent primes (q|s in {1,3} mod8, q|e in1 mod3) hold. For p not dividing the relevant base,
    2^(2s)+1=5 mod p^k,           5^e+1=6 mod p^k,
because s,e are1 mod phi(p^k). The base-prime source valuations themselves are automatically zero. In particular the only ordinary prime <=B0 sourced by either is 3, with v3(5^e+1)=1 if k>=2. By taking growing B0,k and larger distinct s,e, these finite source tests can hold with both exponents arbitrarily large. This is stronger in scope than merely avoiding a fixed list of direct binary/five collisions, but is an obstruction to a proof method, not a counterexample to H2: the high source factors and their descendants have NOT been checked for collisions, closure or correct hub valuations. No claim of literature-wide novelty; compare the fixed-modulus obstruction in global-budget-20261204/CROSS_SOURCE.md.

Thus source-free-prefix restrictions and exponent-only congruences cannot alone bound a. They must be combined with actual recursive descendant supply, or another new global restriction. Similarly a finitely branching tree can have an infinite branch. The earlier all-size uniform tail bound and diagonal compactness show that an unbounded exact family would yield an infinite limit support of rational abundance (for odd e and a->infty, F(P'lim)=3/2 if e->infty, or 3/[2(1+5^-e*)] for fixed e*); finite limit support is impossible by the even denominator. This earlier reduction needs no uniform leaf count; it does not imply that every infinite locally admissible forest is a limit of exact solutions. Excluding all such necessary infinite limits (or using further exact global restrictions) remains the genuine missing theorem. We have not proved that theorem in this run.

## 6. Reproduction and remaining obligations

Run from this directory:
    python certificate.py --masks /tmp/masks.txt > /tmp/result.json
    cmp verification.json /tmp/result.json
    python certificate.py --reverse --masks /tmp/masks-reverse.txt > /tmp/reverse.json
    cmp independent.json /tmp/reverse.json
    cmp /tmp/masks.txt /tmp/masks-reverse.txt
The prior audit.py is loaded relative to this directory and its Git blob is checked; --prior PATH is an optional local override. Both final actual runs completed, results and projection masks were byte-identical. During the initial independent run, a variable reused after the high-leaf calculation corrupted only the reported high-leaf candidate count; corrected before the final two runs. All actual inequalities and counts were unchanged. No failed or partial computation treated as a proof. Executed certificate.py Git blob 33154317cb08bbe29da9db1b754f40c01fc437d2, SHA256 d7beeba76ebe0d95014b8b5b7fa80eb09bb74352dc5deec7aa6840e69495ac40. Final JSON blob 405a91af19aca20532c7eebd089e1b1b58a242ed, SHA256 45379d3aeced302cbcf6a9405e56188d8fca8a3bcde5977e5db09e9f0b162041. The 2980 sorted masks are reproducibly generated by --masks, SHA256 99f735cf4abbc4d780be0f2bf296125297fe09e4a9899ba3390e7c56866d4c26; this full mask text is not separately uploaded. The exact source and summary results are archived. Local Lean/lake unavailable; no new kernel verification. Original H2 and https://www.erdosproblems.com/1052 remain open. The result is new all-size finite prefix pruning and an explicit limit to direct source tests; not a solution to the infinite-branch problem. No old-repository or official assignment change.
