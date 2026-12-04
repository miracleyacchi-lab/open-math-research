# Erdős 1052 — nested modular returns, nonrecurrent ancestor words, and a computable complexity-gap theorem

2026-12-04 JST. M: paper proofs; C: executed exact arithmetic checks. O: original H2 and the exclusion of every infinite branch remain OPEN. No upper bound on total leaves, exceptional vertices, source transfer, ordinary prime labels, or exponent is assumed in the nested-return obstruction. The final complexity-gap corollary is conditional on a fixed complexity parameter; we DO NOT assert that this parameter is uniformly bounded in actual solutions.

## 1. Setting and source audit

Use the unchanged exact balance
    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p,   (E)
with a,e positive and P a finite set of distinct primes other than 2,5. The ordinary valuations imply complete hereditary closure: every ordinary factor of every p+1 occurs once in P, and every ordinary prime receives exactly one incoming occurrence, counting the two sources. The ordinary parent-child edges run from p to each ordinary prime q|p+1. They strictly decrease labels. Each ordinary prime has at most one parent; thus the two source forests are complete and disjoint. Write h_p=v2(p+1), w_p=v5(p+1), F(A)=prod_(p in A)(1+1/p).

For Sections 2–4 one needs only a set of ordinary primes, finite or infinite, with complete ordinary-child closure, squarefree ordinary child factors and unique ordinary parentage. No source parity or exponent assumption is needed. In particular the new modular result also applies to an infinite locally stabilized support, without falsely treating its parentless vertices as source roots. The original H2 target is ../../Research/legacy/phase9/target_H2.txt, blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623.

Starting ledger blob 8f3726e0ada58c24b669610cc33ef3c4b0a77155. Reviewed the previous [million-prefix MITM proof](../termination-prefix-mitm-20261204/PROOF.md), the archived [both-forest compactness](../../Research/legacy/phase9/BOTH_FORESTS_COMPACTNESS.md) and [uniform-tail audit](../../Research/legacy/phase9/UNIFORM_TAIL_SEMANTIC_AUDIT.md), [multiple rays](../../Research/legacy/phase9/prior_notes/multiple_rays.md), [unconditional audit](../../Research/2026-12-02/unconditional-audit/README.md), [reverse-ray rigidity](../../Research/2026-12-02/reverse-ray-rigidity/README.md), [unrestricted one-ray irrationality](../../Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md), [multiray barrier](../../Research/2026-12-01/resume/task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md), affine-ray-separation, adaptive-alphabet, simultaneous-compression and [repeat-programs](../large-target-balance-20261204/REPEAT_PROGRAMS.md). The one-ray irrationality theorem for arbitrary integer multipliers, periodic-cycle obstruction, conditional word-program finiteness and uniform all-size tail are prior results, not counted as new. The new argument concerns nested copies of a prefix under arbitrary affine multipliers, not merely repeating a fixed period or bounded-size nested repetition program. These are targeted source reviews, not an exhaustive reproof of every archived file. No literature-wide novelty claim. Public problem status: https://www.erdosproblems.com/1052 remains open.

## 2. A finite nested-return obstruction

Let q_0<q_1<...<q_N be an actual ascending ancestor path. Set p=q_0 and m_i=(q_i+1)/q_(i-1) for i=1,...,N. The m_i are integers >=2; they include any ordinary siblings as well as 2,5 powers. Crucially p does not divide any m_i: for i=1, ordinary squarefreeness removes p from the cofactor; for i>1, the unique ordinary supplier of p was already q_1+1. Hence every affine map
    g_i(x)=m_i*x-1 mod p
is a permutation of Z/pZ. The prime assumption ensures q_i mod p is nonzero for i>0.

More generally, start with ANY finite unit-multiplier word modulo prime p, and let
    F_t=g_t o ... o g_1, F_0=id,
so q_t mod p=F_t(0) in the actual path. Suppose positive offsets r_1,...,r_k satisfy
    S_0=0, S_j=S_(j-1)+r_j<=N,
    m_(r_j+i)=m_i mod p for 1<=i<=S_(j-1).                 (1)
The first offset has an empty matching condition. The offsets need not be equal, increasing or nonoverlapping. Only congruence of multipliers is required.

Set G_j=F_(r_j). For every 0<=t<=S_(j-1), equality of the matched prefixes gives F_(r_j+t)=F_t o G_j. By induction, for any subset I of {1,...,k},
    F_(sum_(i in I)r_i) = G_(i1) o ... o G_(is), i1<...<is. (2)
The written composition order has G_(i1) outermost. This order matters and no commutativity is assumed.

If k=p then the p+1 elements F_(S_0)(0),...,F_(S_p)(0) of Z/pZ have a repeated value at i<j. By (2), F_(S_j)=F_(S_i) o G_(i+1) o ... o G_j. Cancel the invertible F_(S_i). Therefore (G_(i+1) o ... o G_j)(0)=0. Applying (2) to the interval i+1,...,j shows F_t(0)=0 for the positive index t=S_j-S_i<=N. Thus in a genuine prime path p divides q_t>p, impossible.

**Theorem A (absolute finite recurrence obstruction): an actual prime ancestor path admits at most p-1 nested returns of the form (1), where p is its starting prime.** This bound is independent of the multipliers' magnitude, the number of leaves, branches or ordinary vertices, and the source budgets. The proof allows arbitrary branching along the path; only actual squarefree unique supply is needed to make the affine maps invertible.

If a finite multiplier word satisfies a prefix return-time bound R(l)<=C*l at every needed length l>=1 (C a positive integer), take r_1=1 and S_j recursively. The obstruction occurs no later than (C+1)^(p-1) symbols provided the required repetitions lie within the finite word. Indeed S_1=1, S_j<= (C+1)S_(j-1). This is a consequence under the stated return-time property, not a claim that every word satisfies it. Constant and periodic words are special cases; recurrent nonperiodic words are covered as well.

## 3. Nonrecurrent suffixes and unbounded factor-complexity surplus

For an infinite actual prime ancestor path, call the multiplier residue word at starting prime p recurrent if every finite prefix occurs again at a positive offset in that word. We do not require a bound on the offset or uniform recurrence. If it were recurrent, we could successively choose p offsets in (1), obtaining a contradiction to Theorem A. Consequently for EACH vertex q_i there exists a finite positive length l_i such that the multiplier block starting immediately above q_i, reduced modulo q_i, never occurs again later in that suffix. This also forbids repetition of the exact integer block. This holds even in an infinite component with infinitely many branches.

Let c_w(n) count the distinct length-n consecutive blocks of the actual integer multiplier word w along an infinite ancestor path. An infinite alphabet is permitted (infinite counts are interpreted as +infinity). We prove
    **c_w(n)-n -> +infinity as n->infinity.**                 (3)
Fix arbitrary J>=1, take l=max(l_0,...,l_(J-1)). For every n>=l the first J length-n blocks are pairwise distinct and occur nowhere in the tail beginning at index J, by their private prefixes just proved. That tail cannot be eventually periodic, since an eventually periodic word has a recurrent suffix. Its number of length-n blocks is at least n+1: if a nonempty infinite word has <=n such blocks, the nondecreasing block counts from length zero (one empty word) have an equality at some adjacent lengths <=n, so every block at that length has exactly one right extension. The finite deterministic state sequence is then eventually periodic (the length-zero case gives a constant word). This is the elementary Morse–Hedlund argument. Combining the J extra blocks with the tail gives c_w(n)>=n+1+J. As J was arbitrary, (3) follows. This is stronger than merely excluding eventually periodic words or giving c_w(n)>=n+1.

For a complete admissible ordinary forest P define its global factor language as follows. Each upward edge q->p carries the actual multiplier (p+1)/q, including siblings. Each terminal leaf ell has a virtual first edge labeled ell+1. Consider all consecutive finite blocks along all upward paths, allowing the virtual edge only at a leaf. Let c_P(n) count the distinct words of length n in this language, and
    D(P)=sup({0} union {c_P(n)-n:n>=1}).
For finite P the supremum is a nonnegative finite integer. For infinite P it may be +infinity. Downward-closed restriction only removes path words: each retained original leaf remains a leaf, and every retained edge keeps its label. Thus c_P(n) and D are monotone under downward-closed inclusion. The virtual leaf symbols are distinct, giving
    L(P)<=c_P(1)<=D(P)+1                         (4)
when D is finite.

**Theorem B: every infinite admissible ordinary prime forest has D(P)=+infinity.** If it has infinitely many leaves this follows at length 1. Otherwise all vertices are covered by the finitely many complete ascending paths from the leaves, since each vertex has a strictly descending finite path to a leaf and each leaf has unique parentage. Hence at least one ascending path is infinite. Its entire factor language is included in the forest language, and (3) implies the theorem. We have not asserted that an infinite admissible forest cannot exist: the unbounded-D possibilities remain. In particular this does not assume a priori a bound on the leaf count and does not eliminate all multiple-ray irrational-product limits.

## 4. Effective separation for a fixed complexity parameter

This is a precise additional corollary, not a universal bound for H2. For every fixed integer K>=0 and every rational T>1 there is a computable rational delta(K,T)>0 such that
    D(P)<=K and F(P)<T  ==>  F(P)<=T-delta(K,T)            (5)
for all finite complete ordinary forests, including the empty forest. No source constraints are required here, and no bound on maximum ordinary label is an input.

Proof: put L=K+1. By (4), at most L leaves occur. Choose a child for each internal vertex or simply cover the forest by full ascending paths from the leaves. On every ascending path p_next-1>=2(p-1). Thus if the first label outside a sorted prefix A is r, the logarithmic contribution of all outside vertices is at most 2L/(r-1). Overcounting overlapping paths only weakens the estimate. For a completion P with F(P)<T, writing f=F(A), use
    F(P)-f <= F(P)*log(F(P)/f) <= 2LT/(r-1).
The first inequality follows from 1-exp(-x)<=x for x>=0. If r>1+4LT/(T-f), then F(P)-f<(T-f)/2.

Construct a rooted search tree starting from the empty support, retaining only prefixes with f<T and D<=K. At each node enumerate every prime r greater than the current maximum, r<=floor(1+4LT/(T-f)), other than 2,5, whose ordinary factors of r+1 are distinct and belong to the current frontier (unconsumed roots). Equivalently generate r=2^h 5^w prod(S)-1, h>=1,w>=0, S any subset of the frontier, and test primality exactly. Adding a vertex consumes its children once. There are finitely many possibilities at every node. All possible true prefixes that could improve f by at least (T-f)/2 are covered. On any infinite branch the increasing union is an infinite complete ordinary-prime forest with unique supply. Every finite collection of its word factors is already present at some finite node, so its complexity is <=K. This contradicts Theorem B. By the finitely branching tree lemma (König), the entire search tree is finite; there is no assumed label or depth cap in this termination proof.

Take delta to be the minimum of (T-F(A))/2 over ALL retained prefixes, including the empty one. It is strictly positive and rational. For any allowed finite P with F(P)<T, trace its increasing prefix in this search. If fully retained, its own gap is >=delta; if the next prime falls beyond the derived cap, the inequality just proved gives gap>=delta. Monotonicity of D and F ensure that no other exclusion can discard an actual below-target completion. Thus (5). Equality F(P)=T is not included; the proof does not require that T be unattainable.

## 5. Consequence for every hypothetical divergent exact family

For E use the exact source identities, rederived by cancellation:
    X=v5(2^a+1)+sum_(D2)w_p,
    Y=sum_(D5)h_p,
    1<=X<=e, Y<=a,
    (1+2^-a)F(D2)=5^X/2^Y=Q_X,
    (1+5^-e)F(D5)=2/Q_X.
Both products are >=1, so 1<Q_X<2, Y=floor(log2(5^X)), Y>=2X. For the full P,
    F(P)=2/[(1+2^-a)(1+5^-e)]<2.
If D(P)<=K, use delta(K,2) and choose an integer M>=2 with 6*2^-M<delta(K,2). Both a,e>=M would give 2-F(P)<6*2^-M, contradiction to (5). Thus a<M or e<M, hence X<M from the exact budgets. For each integer 1<=x<M define Q_x=5^x/2^floor(log2(5^x)); both Q_x and 2/Q_x are in (1,2). The two complete source forests are downward closed, so each has D<=K. Compute the finite positive minimum delta_* of delta(K,Q_x) and delta(K,2/Q_x) over this range. The exact identities yield
    Q_X-F(D2)<2*2^-a, (2/Q_X)-F(D5)<2*5^-e.
Choose A>=M with 2*2^-A<delta_*. Then both a<A and e<A. This constructs a computable simultaneous bound for the fixed-D class. No need to assume an independent leaf bound, transfer bound, finite multiplier alphabet of prescribed numerical values, or bound on the number of nontrivial multipliers.

Equivalently **in every hypothetical exact sequence with max(a,e)->infinity, D(P)->infinity.** This is an unconditional necessary restriction on all escaping solution families, across all parities and not only the 1951 branch. The quantitative function is computable by the preceding search but not presented as a feasible closed-form numerical bound for large K. The missing result is to prove a uniform upper bound on D(P) from the actual source equations, or to rule out forests with unbounded D directly. We have NOT established either result. In particular, when a divergent limit has infinitely many leaves, D is infinite trivially; when it has finitely many leaves, the new argument forces every infinite path to have private prefixes and unbounded excess factor complexity. It does not prove that all nonrecurrent words are impossible.

## 6. Executed verification and limitations

Run from this directory:
    python audit.py > verification.json
    python independent.py > independent.json
The primary program was run twice, with byte-identical output. Its integer tests exhaust 25184 finite residue words at three small moduli, including 710 nested-return cases and 6668 zero-avoiding words; 225 additional deliberately nested fixtures (multipliers may differ by multiples of the modulus). Total 935 nested fixtures give zero witnesses; 14106 contiguous and 17800 general subset composition checks. These are overlapping counts. It checks 32 modular word examples, including Thue–Morse and Fibonacci words (nonperiodic recurrent examples), periodic words and sparse-marker controls; the last controls are not claimed to be prime paths. There are 606 exact ordinary descendant trees through 20000 and 2479 actual prime paths, with 2479 monotone-language prefix checks. They need not satisfy the original source balance. The nine gap-search examples K=0,1,2 and T=5/4,3/2,2 all completed (343 retained nodes total). The independent program enumerates directly all primes in each derived candidate interval by an exact sieve, reconstructs the factor language by separately starting at every upward edge, and reproduces every gap, retained maximum, node and rejection count. Its largest actual derived candidate cap is 96011. Primary resource guards and independent sieve coverage assertion did not trigger; no partial run was counted as a complete proof.

Exact local Git blobs and SHA256:
audit.py bedbfbdc5b37b6e483ef28681866df81cc8ec735 / 5c982a1240c05338d97db17e56f949ab2bddc53ff6c5b92e35251deb8f6c9c42;
independent.py 6a8f7c0ff838e83ae8acf72a923fae9f92748df6 / c0575739a1cf7fa6edb8b92b822ea3400f7a3675592d6642fae3987c4571783d;
verification.json cff1f05896936000ec4182b276b9fadcdb485ef4 / 3580af7ae8f61ae13ffe12dd8fc2fbd04bc40e0bd0d241e9d7e6bb8c22ce6e23;
independent.json 8493ae3a0e0c903a6b04f02d8f0bec4102f3c084 / 74dabd0317783bee9c97d8741dd9a096e5cc697a7022fad1f3a2878ddd60957f.

No probabilistic primality assumption is used. The general proof is the nested-return, combinatorial and compactness argument above, not induction from finite test counts. Lean/lake unavailable locally; no fresh kernel check or axiom audit. No official submission or role change, no old-repository writes. The original H2 and Erdős 1052 remain open. Next mathematical question: exploit the actual source orders or hub valuation equations to rule out the necessary nonrecurrent, unbounded-complexity profiles, without inserting an unproved bound on that complexity.
