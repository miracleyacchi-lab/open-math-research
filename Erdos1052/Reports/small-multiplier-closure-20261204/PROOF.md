# Absolute finite closure of the low-multiplier part of a FiveSupport forest

2026-12-04 JST. User's priority: do not assume an unproved bound on transfer, leaves, exceptions, root labels, or exponents. M: paper reductions; C: executed all-size arithmetic certificates; O: original H2 remains open. Starting ledger blob 88d4efb6c7e24a58ad489cf5227d273ed1b5f822.

## 1. Exact setting and the quantity that is actually bounded

Assume a,e>=1 and a finite set P of distinct ordinary primes (other than 2,5), with exact balance
(2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p. (E)
The ordinary-prime valuation is one, so every ordinary child q of p is a prime divisor of p+1 with multiplicity one, and all such children belong to P and have at most one parent. The edges strictly descend and form a finite forest. Write h_p=v2(p+1), w_p=v5(p+1), M_p=2^h_p 5^w_p. Each vertex p=M_p prod_children q -1. Let desc(p) include p and its complete ordinary descendants.

For any FIXED positive cutoff B, define
    S_B={p in P: 3 not in desc(p) and M_r<=B for every r in desc(p)}.
This is a defined subset of an arbitrary actual forest, NOT an assumption that the whole forest has multipliers <=B. It is downward closed. Every label in S_B is >5 and 1 mod3 (a label 2 mod3 would supply 3). Its multiplier obeys h+w odd by reduction modulo 3. Every leaf of S_B is a true leaf of the original forest. Distinct leaves have distinct labels.

The verified absolute bounds, valid in EVERY exact balance E, regardless of parity, are:
 B | #S_B | sum h over S_B | sum w over S_B | maximum label
20 | 13 | 27 | 7 | 4280919280471
32 | 28 | 75 | 12 | 10285523282130806731635929179
No upper limit on a,e,|P|, leaf count of P, or size/depth of arbitrary trees was assumed. The bounds apply to the defined subsets only.

## 2. Why the finite computation proves these all-size assertions

For B=20 the allowed multipliers are exactly {2,8,20} and possible leaves are {7,19}; for B=32 they are {2,8,20,32} and {7,19,31}. This follows by enumerating h>=1,w>=0 with 2^h5^w<=B and h+w odd, then checking the resulting leaf labels. This finite multiplier enumeration is not a bound on the other nodes of the original forest.

Use one bit per possible leaf. For every nonempty mask A, construct an overestimate of all possible roots of trees with precisely that leaf set, with upper bounds on tree size and total h,w. Process masks in order of increasing cardinality:
- For a singleton mask its leaf is a seed.
- For every unordered partition of A into at least two nonempty blocks A_i, choose one candidate root q_i from each already completed smaller mask. For every allowed M add the seed p=M prod_i q_i-1 if the sound compositeness filter permits it. The size is at most 1+sum child sizes; the charges add the valuation of M.
- Close the entire seed set under unary transitions q -> M q-1. The primary program processes a heap in increasing label order and updates maxima. Every transition is strictly increasing; hence a processed vertex can never later acquire a larger incoming weight.
The crucial fact is that this closure ACTUALLY TERMINATES for the stated B. There is no label bound, depth bound, state bound, or timeout acceptance in the executed proof program. It returns only when all pending unary transitions have been processed. It additionally rechecks closure at every retained label. Failed tests of divisibility or a strong Miller-Rabin witness are sound compositeness certificates. Passing the tests is NOT used as proof of primality; retaining any composite pseudoprime only enlarges the candidate set. Likewise ignoring collisions between different relaxed child trees cannot omit an actual tree.

Completeness follows by induction on the leaf mask and then the number of unary vertices above the first branch. Every true branching vertex splits the distinct leaves into a partition, and every true unary parent is covered by the closure. An arbitrary true forest splits a subset of available leaf masks into disjoint blocks, so add the component maxima; missing masks may be filled with additional relaxed leaves without reducing an upper bound. This proves the bounds for all finite forests, not merely those below a chosen label cutoff.

The primary audit.py found 206 states for B=20 and 85693 for B=32. For B=32 it checked 643912 branch candidates and 342772 unary transitions, then 342772 closure rechecks. Independent.py uses a FIFO reachability closure FIRST and subsequently sorted backward weight computation from q+1 divisible by an allowed M. It uses a longer list of strong-test bases and independently reproduces all label counts, label ceilings, and vertex maxima. It also calculates the charge maxima shown above. Both methods use only Python standard library integer arithmetic. No probabilistic primality acceptance enters the upper-bound proof.

## 3. Absolute bound at B=50 using the ALREADY PROVED mandatory core (odd-e H2)

Restrict to odd e>=41 in the exact H2 domain. Then 3 is a five-source root; uniqueness excludes all other 2 mod3 labels. Also a=2s, s odd: odd a would repeat 3, and 4|a would make the five-free binary source 2 mod3 although its ordinary factors are all 1 mod3. If a=10 then 41 is a binary root and supplies 3 again; for a=2,6 the entire binary closure gives X=1, so Y=floor(log2 5)=2 and D5 consists only of the root3, forcing e=1. Hence a>=14. Furthermore v5(2^a+1)=1: ord_25(2)=20 and 2^10=-1 mod25 imply a=10 mod20 if 25 divides the source, then 41 divides it and supplies 3 again.

The earlier [global-followup theorem C](../../Research/undated/global-followup/erdos1052_global_followup_proof.md) forces the eight labels 7,13,103,19,37,73,31,61 in this exact range. Their integer factorizations and unique supply force the three blocks
    (7,13,103), (19,37,73), (31,61)
listed upwards. The current session fetched the exact [old certificate](../../Research/undated/global-followup/erdos1052_global_followup_certificate.json), blob 20d04d24729a59bb04c03627673379fa838cdbdc, its proof blob 44ede3b6859dab5d38731eff84aac547d54fc6b7, and verifier blob 2d69926ddf36c2fe471e7ea3e2943d8b133c159a and archived result. A separate BigInt checker reverified ALL eight needed absence cases, with rounded-up scaled log upper bounds, a geometric infinite tail and rounded-down log lower bound. See prior_core_check.json. It did not recount these old results as new or rely on unproved upper bounds on any variable.

All eight mandatory labels belong to S_50 because their complete descendant subtrees have multipliers <=50. At B=50 the allowed multipliers are {2,8,20,32,50}; the only possible leaves are still 7,19,31, since 49 is composite. The fixed edges mean we must contract each mandatory block to its top seed with its actual size and charges. Every actual S_50 tree contains entire blocks, not arbitrary subsets of the three mandatory blocks: every mandatory child has its specified parent inside S_50. Thus the same exhaustive mask algorithm with these weighted seeds gives
    **|S_50|<=39, sum h<=93, sum w<=28.**
The complete relaxed closure has 37537 states, maximum label 412103704876588719325991666694833673540760939. The exact upper bound on abundance of the whole defined subset is
    F(S_50) <= 54975581388800000000/38302332613595429179.
These independent maxima need not be attained simultaneously. There is no assumed cap on the number of high multipliers in either source.

## 4. Source-specific all-range obstruction

Use the genuine separate source equations, NOT just the local forest equations. If the entire binary forest has multipliers <=50, it is a forest of some subset of the three contracted blocks. In particular its true root product R appears among the finitely generated products of candidates for disjoint leaf masks, and 5R=2^a+1. Likewise if the whole five-source forest other than 3 has multipliers <=50, its true residual root product R is generated, and 6R=5^e+1. These identities use exact unique ordinary supply and the established direct v5=1, not an arbitrary assignment of exponents.

core_audit.py enumerates all 122052 root products of all subsets (allowing extra relaxed configurations). For each it checks by repeated exact division whether 5R-1 is a power of 2 or 6R-1 is a power of 5. The only exponents obtained are a=2 and e=1 respectively (empty product R=1). Independent.py checks the same set using exact powers generated up to the *computed* maximum root product, rather than testing by division. Therefore:
    **In every odd-e H2 solution, EACH source forest contains a vertex with multiplier M_p>50.**
In particular one cannot reduce either whole source to an arbitrary finite 50-alphabet forest. This is a necessary property of all solutions, not a new assumption about them, and not the assertion that all larger multipliers are impossible.

## 5. Uniform high-multiplier tail, without bounding their count

For odd-e H2 put P'=P minus {3}. Then F(P')<3/2. The deleted complement U=P' minus S_50 is exactly the union of ancestor paths (including their starts) of vertices with M_p>50. Along an upward path from p, every next label >=2p-1; telescoping the minimal sequence 1+2^j(p-1) gives path abundance <=(p+1)/(p-1). Thus
    ln F(U) <= sum_{p:M_p>50} 2/(p-1).
For a high internal vertex choose any ordinary child q. These q are all distinct by unique supply and q>=7. The least allowed multiplier >50 is 80. Since p-1=M_p prod_children q-2 >=79q, their combined contribution is <20/(21*79): indeed sum_{q in P'}1/q <= (8/7) ln F(P') < (8/7)*(5/12)=10/21 using ln(3/2)<5/12 by its alternating series. This bound is valid for arbitrary branching and arbitrarily many high vertices.

Each high leaf has a distinct pair (h,w) with p=2^h5^w-1 and h+w odd. Sum 2/(2^h5^w-2) over the sound-filter retained candidates in 1<=h<=20,0<=w<=10 with multiplier >50. Outside this rectangle bound each term by 3/(2^h5^w); the full geometric tail is at most
    3*(5/(4*2^20)+1/(4*5^10)).
The exact rational sum of these terms and the internal contribution is <3/40 (approximately 0.07338; see core_verification.json, all comparisons exact). Hence without ANY count cap on high vertices:
    **F(P') < (40/37) F(S_50).**
This is an absolute upper bound on the multiplicative contribution lost in the cutoff; it uses exp(x)<=1/(1-x) for 0<=x<1. In particular the finite bounded part is genuinely useful for an unconditional abundance certificate if a sufficiently strong gap can be established. But with the present maximum F(S_50), the upper bound (40/37)*F(S_50)_max is about 1.55168, still greater than 3/2. It does not contradict exact balance. No claim of closing the odd-e branch or of an absolute a/e cap.

## 6. Reproduction and scope of the remaining problem

Run from this directory:
    python audit.py > /tmp/base.json
    cmp verification.json /tmp/base.json
    python core_audit.py > /tmp/core.json
    cmp core_verification.json /tmp/core.json
    python independent.py > /tmp/independent.json
    cmp independent.json /tmp/independent.json
Both primary scripts were actually executed twice with byte-identical JSON; the independent implementation completed and all compared fields matched. Exact scripts and outputs are archived. The initial exploratory search at B=50 without mandatory blocks, and B=80 with the blocks, did not finish within its resource limit; no finite closure at those larger/unrestricted settings is asserted. The published proof scripts for the successful settings do not accept on an abort and have no artificial depth/label cutoff. No actual H2 solution is constructed by any relaxed state. No new Lean build/kernel verification; local lean/lake unavailable.

Read the latest ledger, signed-half ancestor-gap, aggregate-affine, adaptive-alphabet, joint-budgets, small-prime-capacities, global-budget/EXCEPTIONAL and PSEUDOFOREST_BALANCE, earlier high-dyadic prefix, global-followup, leaf-packing and odd-root reports. This is targeted review of the relevant prior work, not an exhaustive reproof of all historical files. Primary literature status checked through the original problem page https://www.erdosproblems.com/1052 and Graham, Unitary Perfect Numbers with Squarefree Odd Part, FQ 27 (1989), 317--322, https://www.fq.math.ca/Scanned/27-5/graham.pdf. No literature-priority claim.

Original H2 (../../Research/legacy/phase9/target_H2.txt) and original Erdős #1052 remain OPEN. The next required task is to control the HIGH-multiplier part without assuming its count, not to insert a fictional uniform bound into a previously conditional theorem. For every larger cutoff one must either prove termination/coverage of the complete relaxation and obtain a separating gap, or develop a new all-size argument. The current absolute constants control only S_B; no absolute bound on a,e,X,total leaves or total exceptional vertices is established. No official submission, assignment, or old-repository change.
