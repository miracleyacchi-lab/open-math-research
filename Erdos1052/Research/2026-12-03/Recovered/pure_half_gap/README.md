# Erdős 1052 — complementary-source obstruction to a one-charge packet

2026-12-03 JST. **Original H2 remains open.** M = paper proof; C = exact executed finite certificate used inside a uniform proof; P = uncompiled formalization candidate; O = open. This run does not communicate with GitHub. It uses previously retrieved definitions and local archives. The main new ingredient is a coupled bound on two complementary parts of the full ordinary-prime forest, not a claim that the total charge or leaf count is uniformly bounded.

## 0. Target and provenance

Unchanged target ID `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. Prior exact target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` at commit `2e097d213e8b7e4447bcde38f84bdfc2da48dc40`; previously pinned parent blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. This run has only those prior references, not the actual parent/target Lean file; local filesystem and saved-file search did not recover it. No new claim of reading the exact official Lean type, current ledger, PR, or lease. Prior K04–K06 (source 5 cap, exact balance and unique ordinary supply, disjoint complete forests) are the inherited connection to H2. No stronger hypothesis has been substituted for H2 or called an official proof. The four relevant local ZIP manifests were independently checked (53 entries, see `prior_integrity.txt`). In particular the prior two-charge remainder proof assumes a global two-vertex limit, and its pure-half test was restricted to 20 residual forests. Here the other half and all of D5 are unrestricted. The pure-minus argument below is reused, not claimed as a new theorem. The one-charge complement argument is new relative to the accessible reports; an exhaustive comparison with all unpublished work is not possible.

Let a,e be positive integers with e>=41, 8 not dividing e, and P a finite set of distinct primes other than 2 and 5. Assume

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.   (E)

Use the inherited c=v5(2^a+1)<=2. For ordinary p, write

    p+1=2^h_p 5^t_p prod_{q in children(p)} q,
    h_p>=1, t_p>=0.

Equality (E) gives exactly one ordinary supplier per p: a source or a parent. No repeated ordinary factors or shared ordinary descendants are permitted. Every child is smaller than its parent. The two complete source forests D2,D5 partition P. Define F(S)=prod_{p in S}(p+1)/p, X=c+sum_{D2}t_p, Y=sum_{D5}h_p. Then

    F(P)=2/((1+2^-a)(1+5^-e)) < 2,
    F(D2)=5^X/[2^Y(1+2^-a)],
    F(D5)=2^(Y+1)/[5^X(1+5^-e)],
    Y=a-sum_{D2}h_p=floor(log2(5^X)), e=X+sum_{D5}t_p.

A complete packet means a union of full trees rooted at actual source roots. Both it and its complement are downward closed, and the inherited ordinary supplies inside each are unchanged. In particular an odd divisor A of 2^a+1 selects the complete packet S descended from ordinary primes dividing A; because ordinary supply is unique, no repeated ordinary factor occurs. Put H=sum_S h, W=v5(A)+sum_S t. Telescoping gives A F(S)=2^H 5^W. A divisor may include some or all powers of 5; all statements below use the exact chosen W.

## 1. M/C — a forbidden interval for every complete packet with at most one ordinary five-adic unit

**Theorem A.** Under (E), a>=14 and e>=41, there is no complete packet S (even a union of trees from both sources) such that

    sum_S t_p <= 1,    12499/10000 <= F(S) <= 12501/10000.                 (I)

This is uniform in all forest parameters of S and its complement. In particular no cap on X or e, or on the number of mixed vertices outside S, is assumed. The proof of A does not use c<=2 or 8 not dividing e. It does not prove that all H2 solutions contain such a packet.

### 1.1. Rigorous infinite tail

Choose the smallest child at each internal vertex. This partitions any forest into disjoint upward paths: every vertex either starts at a leaf or follows its selected child, and each ordinary vertex has at most one parent. Along an upward path q>=2p-1. Starting at label p>=3, each successive label is >=1+2^j(p-1); comparing products term by term and telescoping the resulting factors gives a path product at most U(p)=(p+1)/(p-1). This is the same basic path comparison as Graham (1989), here applied to smooth multipliers and complete subforests. No finite depth bound is assumed.

At cutoff B=16384 let S0={p in S:p<=B}. This prefix is downward closed. Put r=number of prefix roots, w=sum_{S0} t. In (I), 3 is absent, since F(S)<=1.2501<4/3. All its labels are consequently 1 mod 3: any ordinary p=2 mod 3 would supply 3. Every high path is anchored at a distinct prefix root (at most r) or starts at an actual high leaf. Each anchored high path contributes at most U(B+1)=(B+2)/B. Every high pure leaf is a Mersenne prime 2^h-1, so h>=15, h odd. Its path cap is 1/(1-2^(1-h)). The sum over all odd h>=15 of 2^(1-h) is 1/12288. Since for nonnegative x_i<1, prod(1-x_i)>=1-sum x_i, their entire path contribution is <=12288/12287. The number of high mixed leaves is at most 1-w, by the total ordinary five-adic budget. Their path caps are again <=U(B+1); a mixed internal vertex does not require a new path. Thus

    F(S0) <= F(S) <= F(S0) * (12288/12287) * ((B+2)/B)^(r+1-w).          (T)

This covers arbitrary labels, depth and branching beyond B, even though the low prefix is finite.

### 1.2. Complete finite certificate forces 7,19,31 into S

For each prime p<=B, its subtree is determined by the exact factorization of p+1. Reject a repeated ordinary factor, child 3, or total charge>1. Process smaller children first, rejecting overlaps of their descendant sets. A tree has a nonempty set of actual leaves. Overlap of two vertex sets entails a common descendant leaf, so disjoint leaf sets are equivalent to disjoint subtrees. All low forests are covered by collections of trees with pairwise disjoint leaf sets, including the empty forest. Any prefix ratio>=2 may be discarded because (E) requires F(P)<2 and all factors exceed one. This is an induction on actual tree size and then a complete disjoint-set partition, not a heuristic prime sampling.

`charge_gap.py` constructs all 96 possible low rooted trees, whose possible leaves are [7,19,31,79,127,1279,5119,8191], and 21,018 disjoint low forests. There are 13,662 forests not containing all of {7,19,31}. Of these, 7,452 have the whole high-tail upper bound (T) strictly below the lower endpoint of (I), and 6,210 have their low ratio strictly above the upper endpoint of (I). Exact extremal separation:

    max lower-side upper bound = 263979439227360 / 211206790494491 < 12499/10000,
    min upper-side low ratio    = 1310720 / 1047877 > 12501/10000.

All 15 low forests whose intervals can meet (I) contain 7,19,31. They are *not* asserted to extend to actual solutions. `verify_charge.py` independently reconstructs complete descendant sets by trial division and recursively enumerates increasing root subsets, checking full-set overlaps and actual products of (p+1)/p. Its canonical digest of ALL 21,018 rows matches the mask computation (including root labels, charge, exact ratio, upper bound, and anchor flag): `221adc48bc32d3fbba5086baf20a7705e139e6e5f4ce25a8664fd48ae2960b66`. Thus the conclusion 7,19,31 in S holds without limiting any high labels.

### 1.3. Complement bound with arbitrary charge and depth

The complementary full forest C=P\S cannot use 7,19,31 anywhere. Its smooth leaf labels are primes 2^h5^t-1 with h>=1,t>=0. There is no bound on t, on the number of mixed vertices, or on the number of leaves in C. Use cutoff B'=1024. For any path starting at p<B', if its next parent is branching, our smallest-child selection implies q>=2p(p+2)-1. If it is unary, q=2^h5^t p-1. Let L(p)=min(B',2p(p+2)-1). A path whose next label >=L(p) has remaining factor at most U(L(p)). Otherwise its next label is one of the finitely many ordinary prime unary candidates q<L(p), excluding 7,19,31. Define E(p)=(p+1)/p times the maximum of U(L(p)) and E(q) for those candidates, and E(p)=U(p) if p>=B'. Termination is also covered because U>=1. The recursion strictly increases labels and stops at the cutoff. It gives an upper bound, allowing candidates that need not actually fit a complete forest. Every genuine selected path is bounded by E at its first label.

Exactly five possible leaves <=1024 remain: 3,79,127,199,499. Their E caps, in this order, are

    1312000/878757, 328000/320199, 131200/129921,
    410000/406131, 1025000/1019931.

For high smooth leaves, let G=sum_{h>=1,t>=0,2^h5^t>B'+1} (2^h5^t)^(-1). Put k=floor(log_5(B'+1))=4 and h_t the least positive h with 2^h5^t>B'+1. Then

    G=sum_{t=0}^k 2/(2^h_t*5^t) + 1/(4*5^k) = 869/128000.

Because U(p)=1/(1-2/(p+1)), the contribution of all high leaves is at most 1/(1-2G). All labels are distinct, so each smooth pair is charged at most once; all pairs (even those giving composite leaves) were allowed in the upper bound. Consequently

    F(C) <= prod_{p in [3,79,127,199,499]} E(p)/(1-2G)
         = 1518550397747200000000000000000000 / 955977618469425323803673794893873
         < 159/100.

The independent calculation factorizes all prime q+1 up to 1024 and computes the unary-edge recursion by descending labels rather than enumerating candidate smooth multipliers. It matches every displayed cap and the exact high-leaf sum. Combining with (I),

    F(P)=F(S)F(C) < (12501/10000)*(159/100)
                      < 2/((1+2^-14)(1+5^-41)) <= F(P),

contradiction. This is the coupled complement argument; in particular no condition on the other source or its transfer budget occurs.

## 2. M — apply Theorem A to a full source packet normalized close to a power of 2

Set eps14=32769/536870912=2^-14+2^-29. Suppose a>=14 and an odd source factor A has W=1, with 1-eps14<=A/2^d<=1+eps14 for an integer d>=2. Since A F(S)=2^H*5 and 1<=F(S)<2, H=d-2: H<=d-3 gives F<= (5/8)/(1-eps14)<1; H>=d-1 gives F>= (5/2)/(1+eps14)>2. Therefore

    (5/4)/(1+eps14) <= F(S) <= (5/4)/(1-eps14).

The entire interval is contained in (I), and sum_S t<=W=1. Theorem A rules out the full packet. This applies to all a,e parities wherever the specified factor exists; no pure-forest condition or bound on complementary trees is needed.

For instance, for M>=14 and odd q>=3 with a/(Mq) a positive odd integer, A=(2^(Mq)+1)/(2^M+1) divides 2^a+1. Its normalized ratio A/2^(M(q-1))=(1+2^(-Mq))/(1+2^(-M)) belongs to (1-2^-M,1). Hence the entire class W=1 for this packet is excluded, regardless of q, X or forest shape. This is not a proof that any such packet in every solution has W=1.

## 3. M/C — no pure signed half, and no signed half of total charge 0 or 1

Suppose a=2s=4m+2, s=2m+1. The coprime odd factors A_±=2^s±2^(m+1)+1 multiply to 2^a+1 (their difference is a power of 2 and both odd). Write H_± for the dyadic charge and W_±=v5(A_±)+sum t for the ordinary trees of each half. Exactly one half has a positive source 5-valuation; the inherited cap is c<=2. No assumption is made on the other half or D5. The following uniform caps hold:

* If W=1 in a half and m>=14, its normalized factor is within eps14 of 1, and section 2 gives contradiction. Hence a<=54 for any such solution.
* If W=0 in a half and m>=9, contradiction as below. Hence a<=34.
* If a half is entirely pure (all its ordinary t=0), then W in {0,1,2}; for m>=9 all three possibilities are impossible, using the sharper pure-gap certificate below. Thus a<=34 for this class even though W=2 was not covered by the one-charge theorem.

### 3.1. W=0, reused forced-chain argument with all-range assumptions checked

For A_+>2^s, F=2^H/A_+>=1 forces H>=s+1. For m>=9 let eps9=1025/524288=2^-9+2^-19. Then F>=2/(1+eps9)>313/160. But e odd, e=2 mod 4, e=4 mod 8 force respectively ordinary five-source root 3, 13 with child7, 313 with children157->79 (since 5,25,625 powers plus one divide as appropriate). Their F(D5) lower bounds are 4/3,16/13,320/313. Thus F(S)<=2/F(D5)<=313/160, contradiction.

For A_-<2^s and A_->2^(s-1), F>=1 and F<2 force H=s. This nonempty pure forest has F<1/(1-2^-m). Every pure leaf 2^h-1 contributes 1/(1-2^-h), so h>m. Two leaves would use >=2m+2>s total dyadic charge. Thus exactly one leaf, one root, and a unary path. For leaf h0 and subsequent multipliers 2^h1,...,2^hk, the expansion of p0=2^h0-1, p_i=2^hi p_(i-1)-1 yields 2^s-A_-=2^(m+1)-1 as a sum of distinct powers of 2 at the suffix exponents, including zero. Binary uniqueness gives k=m, h0=m+1, all other hi=1, and all labels

    p_j=1+2^(j+1)(2^m-1), j=0,...,m

must be prime. If m>=9 is odd, leaf exponent m+1 is even>2, so its Mersenne number is composite. If m even and m=b*u with b=2^v2(m), odd u>=3, j=2b-2<=m and 2^b+1 properly divides p_j (2^m=-1 modulo that divisor). Otherwise m is a power of 2 >=16, 2^m-1 is nonzero mod 11 (order of 2 is 10); choose j in 0..9 with 2^(j+1)(2^m-1)=-1 mod11, again p_j composite. This is an all-m proof, not the finite regression up to 256. It reuses the prior pure-half path mechanism.

### 3.2. W=1 with pure ordinary trees: sharper bound a<=34

For m>=9 the only possible H is s-2, so the ratio lies in [655360/525313,655360/523263] (the eps9 interval around 5/4). It is below 4/3, hence 3-free. At B=4096 enumerate the complete pure 3-free prefix as in section 1, now with no mixed leaves anywhere. There are 20 possible rooted trees on leaves {7,31,127}, and 146 disjoint forests. Their high-tail factor is <=(3072/3071)*((B+2)/B)^r, since any high pure leaf has odd h>=13. Exact independent verification gives

    every F is <=3147264/2527433 or >=16384/13081.

Indeed all 90 lower-side tail upper bounds are <= the first value and all 56 upper-side prefix lower bounds are >= the second. The whole eps9 interval lies strictly inside this gap. This is a universal spectral separation for pure 3-free forests, not restricted to the previously enumerated 20 residual two-charge global configurations.

### 3.3. Pure W=2

Then the half has source 5-valuation two, which implies s=5 mod10 (powers of 4 mod25 have period 10, only exponent residue 5 gives -1). In each residue s=5,15,25,35 mod40, the factors containing 5 and 41 are opposite, as checked by the full four-row modular table in the arithmetic certificate; periodicity follows from 2^20=1 mod41 and 2^4=1 mod5. Thus ordinary root 41 lies in the opposite half, forcing 3 and 7 as its children. By unique supply, the pure half with W=2 does not contain 3. All its paths start at pure Mersenne leaves other than 3. The four leaves with exponent<17 are 7,31,127,8191; bounding the remaining odd exponents h>=17 by a geometric series gives F<=prod U(p)*(49152/49151)=274877906944/190203311025<1.446. But the exact normalized equality forces H=s-4 and F>=(25/16)/(1+eps9)>1.559 for m>=9. Contradiction.

## 4. M/C — close the capped small exponent region, without using the prior X>=20 claim

The all-range proofs above first give a<=54 in the union of the two structural classes. Only now check a=2,6,...,54. For a<=34, exact factorization and complete ordinary closure (independently DFS and BFS) give collisions at 14,26,30,34. At the five remaining exponents, the exact binary forest gives (a,X,Y)=(2,1,2),(6,1,2),(10,2,4),(18,3,6),(22,4,9). These are necessary exact binary closures, not actual solutions for large e. For invalid rows the partial DFS totals have no valuation-budget meaning. Independent BFS records all repeated suppliers.

Use the forced five-source trees above. At a=2,6, Y=2 and an even e consumes >=4; an odd e forces just root3 (h=2,t=0), hence e=X=1. At a=10, binary forest contains3,7: odd e conflicts at3, e=2 mod4 conflicts at7, e=4 mod8 requires Y>=6>4. At a=18 binary forest again contains3,7; e=4 mod8 forces all of D5 to be exactly the 313->157->79 tree, since Y=6; hence e=X+1=4. These contradict e>=41.

At a=22 binary forest contains 7,19 and Y=9. Odd e forces source root3, consuming h=2. Every other D5 prime is 1 mod3, otherwise it supplies3 twice. All remaining labels >=31 (7,19 unavailable; 13 supplies7; the remaining ordinary primes below31 are 2 mod3). At most 7 such labels are present; distinct odd labels are >=31,33,...,43 in order, and

    F(D5) <= (4/3) prod_{p=31,33,...,43}(p+1)/p = 42336256/26288093.

Even e=2 mod4 is impossible by 7. For e=4 mod8, the forced component uses six dyadic units. If 3 is present among the other vertices it uses two units and at most one other vertex, of label>=11; if absent, there are at most three others of label>=11. Thus F(D5)<= (320/313)*max((4/3)*(12/11),(12/11)^3)=5120/3443. Both upper bounds are strictly less than the exact required F(D5)>= (1024/625)*5^41/(5^41+1). This excludes a=22 for all e>=41.

For 38,42,46,50,54 the extra divisibility certificates are:

| a | contradiction |
|---:|---|
|38|229 and 457 are source primes; 457+1 supplies229 again.|
|42|29 and113 are source primes; both successors supply3.|
|46|1013 is a source prime and 13^2 divides1014.|
|50|125 divides 2^50+1, contradicting c<=2.|
|54|13 and279073 are source primes; 279073+1 supplies139537; 139537+1 and13+1 both supply7.|

Every displayed primality and divisibility check was verified twice by independent exact trial division and integer arithmetic. No search beyond the mathematically derived upper bound is used here. Therefore the original H2 with a=2 mod4 has no solution with either half W<=1, and no solution with either half entirely pure. Equivalently any hypothetical solution in this parity branch has W_+,W_->=2 and each half contains an ordinary mixed vertex. That consequence is not by itself a proof of a uniform cap for all solutions.

## 5. Verification and formalization status

`bash RUN.sh` reruns four standard-library Python scripts and compares each JSON byte-for-byte against the retained execution. Executed successfully. Pure certificate: 20 trees, 146 exact forest rows (90/56 separated), 9 small complete binary closures, and 248 regressions of the universal minus-chain divisor proof. One-charge certificate: 96 trees, 21,018 rows (13,662 missing-anchor rows), 15 relaxed interval-compatible prefixes (all with required anchors); independently matching all-row digest; five complement leaf path bounds and complete smooth-tail sum; five extra small exponent certificates. These finite computations are used only with the exact tail or analytically proved exponent cap. No previous verification count is added to these new results.

`PacketGapArithmetic.lean` is a standalone single-file candidate with six auxiliary arithmetic declarations and `#print axioms` commands. It has no placeholder proofs or added axioms. **No Lean kernel acceptance is claimed**: lean/lake executables and the pinned project were not available (`environment.log`). No official checker or axiom audit executed. The original H2 `.lean` has not been constructed or weakened. The forest coverage induction and the bridge to K04–K06 remain to be formally implemented; in particular the numerical inequalities alone do not establish the certificate coverage in Lean. `UCRT64.md` gives an offline, non-destructive reproduction route. Known from prior record: mathlib v4.33.1 manifest revision `0df444a360eaa60ab8c11dca51a86af692955474`; exact toolchain and checker revision must be read from the existing pinned local workspace, not guessed or upgraded. This file is an auxiliary check, not a one-file official submission.

## 6. O — remaining global obstruction and failed approaches

* Bounded X: earlier work gives bounded e. This run excludes all divergent sequences in a=2 mod4 whose one signed half is pure or has W<=1, but the remaining sequences can have both half charges >=2 and mixed vertices on both sides; no proof of bounded a for arbitrary fixed X. Odd a and 4|a without a near-normalized one-charge packet remain open.
* Unbounded X: all the exclusions above hold without a bound on X, but neither half is forced to have W<=1 and the number of mixed vertices is not bounded. In fact the normalized quantities 5^W/2^floor(log2(5^W)) do not stay near 5/4 as W varies. A fixed forbidden interval cannot imply an absolute bound. The exact full-source packing with arbitrary W remains the central issue.
* We also tried treating all ordinary charge<=1 forests alone, without their complement. The 5/4 interval could not be separated by the tail bound alone; larger exploratory cutoffs still had residual rows. We stopped this direction instead of enlarging the cutoff further and used the mandatory small anchors to bound the *complement*. Those exploratory rows were not independently certified, are not used in the proof, and are not claimed as exclusions. They are also not examples of actual H2 solutions.

No unconditional a or X bound and no numerical completion-rate increase. Future priority: find a packing obstruction for arbitrary simultaneous charges, or prove that an actual divergent solution must contain a packet in a universally forbidden interval. Do not just raise W or the mixed-vertex lower bound. No GitHub communication, official assignment, lease, beat/note, PR or schedule changes. All new research is local and unpublished.

Prior fixed references (not fetched this run):
- Original parent PR https://github.com/lefttosolve2/open-math-agents/pull/42923
- Exact target prior pin https://github.com/miracleyacchi-lab/open-math-agents/blob/2e097d213e8b7e4447bcde38f84bdfc2da48dc40/diagnostics/erdos1052-leaf-integration-20261130/target_H2.txt
- S.W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, path comparison Lemmas 1–2: https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf (the theorem concerns squarefree odd part, not the present H2). Used as method background, not as a finiteness theorem for H2.
