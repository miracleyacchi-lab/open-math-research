# Two-charge forest separation, three-supplier exclusion and local charge forcing

2026-12-10 JST. M/C/O: paper proof with exact finite certificates; no official node closed. **Not published to main**: GitHub API returned HTTP 429 on initial retrieval; repository policy requires stopping repeated requests and writes. Start main could not be freshly verified. Last confirmed prior publications in conversation: `99d4000d2e65ba86b277197344949c106fc9e990` and `a685255cede95e73c43d1e3dd5bcaadcaa4b3161`. Exact previously retrieved official parent/R2 blobs `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`; PR169273 previously confirmed merged. No assumption changes, both e parities and 8|e sibling included. Not a fresh full tree/lease/CI audit. No novelty or completion percentage assertion.

## 1. Two-charge forest separation (all label sizes)

A forest S of distinct odd primes excluding 5 has, for each p, a row p+1=2^h 5^w prod_{q in C(p)}q, h>=1, w>=0, children C(p) subset S, and each child occurs at most once in all rows. Child labels are smaller, so it is a forest. Call a row charged if w>0. F(S)=prod(1+1/p). The theorem is:

**At most two charged rows and F(S)<2 imply F(S)<2-2^-61.**

Proof. Put lambda=2-2^-61. For an increasing path starting at s, every step p' >= 2p-1, so p_j-1>=2^j(s-1) and the reciprocal sum is <=2/(s-1). For any finite set of positive reciprocals with total z<1, prod(1+1/p)<=1/(1-z). This follows from 1+x<=1/(1-x) and prod(1-x)>=1-sum x. We use reciprocal sums, not multiplication of approximate real factors.

Take B=2^m, even m>=6. The prefix of labels <=B is downward closed, with unused roots R. Let k=2 minus the number of charged rows in the prefix. Remove all high charged vertices and their ancestors: their union partitions into at most k upward paths entirely above B, hence reciprocal sum <=2k/B. The remaining high forest is pure. Select a high child whenever one exists to obtain disjoint paths. If a path starts at a vertex with no high child but some low children, its full child set is a nonempty subset J of R. Its starting label is 2^h prod J-1>B. Distinct such starts consume disjoint subsets J. Otherwise a path starts at a high pure Mersenne prime leaf. Let p_J be the first candidate above B with J fixed, skipping at most four candidates certified composite or equal to 5. If all four fail, use the next candidate as a conservative lower bound. For p_J not saturated, any later candidate >=2p_J+1 has path reciprocal sum <=1/p_J. Thus an upper bound for the path starting at p_J that includes 1/p_J also bounds every later choice.

Refine that bound by at most four greedy unit steps. If 2p-1 is certified impossible, all next pure labels >=4p-1, so the remaining sum <=2/(4p-2)=1/(2p-1). If 2p-1 is possible, include its reciprocal and continue. Every nonunit alternative >=4p-1 has total future sum <=1/(2p-1), so taking the greedy envelope is safe, even if a candidate is composite. After four steps use 2/(p-1) for the remaining path. No accepted necessary-test label is asserted prime. This is also safe when a path ends early.

For each subset J let z_J be that upper bound. The contribution of paths starting above low roots is bounded by the maximum sum of z_J over pairwise disjoint nonempty subsets J. Compute by DP: take the least root of a mask, either omit it or use any subset containing it and add the optimum on the complement. This avoids counting the same root as a child of several different high parents.

For high Mersenne leaves, prime exponent h must be odd (m>=6). Test h=m+1,m+3,...,m+11 for prime exponent and necessary primality of 2^h-1. Retained contribution <=sum 2/(2^h-2) plus 16/(3*2^(m+13)), by geometric tail over ALL odd h>=m+13. Coarse high reciprocal sum is <=(2(|R|+k)+4)/B, since each low root or removed charged path contributes <=2/B and all high pure Mersenne starts <=4/B. Refined sum is <=max disjoint-subset packing + Mersenne tail +2k/B. All bounds are on the ENTIRE high part, with no label, depth or branching limit.

If lambda<=F(S)<2, then prefix f<2 and f>=lambda(1-z) for either bound z (vacuous when z>=1). Exhaustive enumeration: start from empty prefix, k=2, add in strictly increasing label order every p=2^h5^w prod J-1<=B with J subset current unused roots, h>=1, w>=0, positive w allowed only when k>0. Apply necessary compositeness rejection only; replace J by p, decrease k iff w>0. Every actual prefix occurs because each child is smaller and not supplied twice. At each intermediate state test as a complete prefix at B; a failed tail test does NOT prune descendants within the stage. Only f>=2 permanently prunes. Extend retained states to next B (16 times larger).

Implementation: prefix lower/upper integers enclose 2^104 f; update lower by l+floor(l/p), upper by u+ceil(u/p). Tail terms are rounded UP in units 2^-104. For z represented by an integer Z, the necessary condition u+2Z>=2^104 lambda follows from f>=lambda(1-z) and lambda<2. No floating-point operations. C++ saturates subset products only above 2^120 (which are already above the enumerated B<=2^62); for cap it uses a conservative lower bound of the start, and crude monotone reciprocal bound when very large. Values above 64-bit are accepted by primality relaxation rather than rejected. The C++ implementation enumerates through m=62; Python arbitrary integers resume the exact exported enclosures at m=66. No true prime is rejected: trial divisibility and failed strong probable-prime tests only. The alternate C++ implementation uses scale 2^112, exact stronger comparison u+2Z>=target+ceil(Z/2^61) when Z<scale, and a top-down rather than bottom-up packing recurrence. Both yield identical stage counts; both continued with their own states to zero at m=66. This is a second precision/implementation replay of the same mathematical search, not a claim of an unrelated independent proof.

| m | visited | coarse survivors | refined survivors |
|---|---:|---:|---:|
| 6 | 224 | 121 | 31 |
| 10 | 14718 | 1711 | 202 |
| 14 | 37136 | 14099 | 1421 |
| 18 | 46607 | 24285 | 4076 |
| 22 | 197737 | 93015 | 7316 |
| 26 | 182631 | 107007 | 7981 |
| 30 | 93032 | 51988 | 7298 |
| 34 | 99742 | 47539 | 2583 |
| 38 | 21081 | 12806 | 812 |
| 42 | 4834 | 3115 | 224 |
| 46 | 1548 | 1001 | 55 |
| 50 | 213 | 150 | 11 |
| 54 | 35 | 23 | 3 |
| 58 | 9 | 6 | 2 |
| 62 | 17 | 16 | 6 |
| 66 | 20 | 6 | 0 |

Therefore no actual forest can have lambda<=F(S)<2. The larger gap 2^-60 was NOT established; surviving relaxed profiles are not UPN witnesses. The previous one-charge gap 2^-43 is a dependency for the two-supplier extension below; local prior_one_charge.py was replayed and closed again. No global label cutoff assumed. M/C (paper proof and exact finite checks), not Lean verified.

## 2. Consequences for all single-five UPNs

Let n=2^a5^e prod P, P distinct odd primes outside 2,5; exact balance prod(p^f+1)=2n. In this domain each ordinary prime has a unique supplier and the above forest is valid, divided into binary and five-source forests P2,P5. Let c=v5(2^a+1). The previous argument c<=2: c>=3 implies a=50 mod100 (check order and residue mod125), which forces both 41 and101 in P and both supply3, a contradiction. Sum of all ordinary w=e-c. If at most three charged rows and e>=81, some w>=27. For Q=2*5^27-1, its label p>=Q. Delete p and its ancestors, a single path; remaining forest downward closed with at most two charges. Using section 1 and V(Q)=(Q+1)/(Q-1),

  2/(1+2^-a)=F(P)(1+5^-e) < (2-2^-61) V(Q)(1+5^-81) < 2/(1+2^-64).

All inequalities of rational constants tested exactly. Thus a<=63. Analogously with at most two charged rows and e>=39, some w>=19, Q=2*5^19-1, inherited one-charge gap gives a<=47 (and certainly <=63). The new e>=39 threshold strengthens prior e>=41.

### Binary source closure through a=63

Write H=sum_{P2} v2(p+1), Y=sum_{P5} v2(p+1), X=c+sum_{P2} w. Since v2(5^e+1)=1, H+Y=a. Telescoping gives F(P2)=5^X/[2^Y(1+2^-a)], F(P5)=2^(Y+1)/[5^X(1+5^-e)]. Both >=1 implies X>=1 and Y=floor(log2(5^X)). Recursively factor 2^a+1 and all ordinary successors, strip 2,5, reject repeated ordinary bases/multiplicities. Exact check 1..63 retains only:

| a | c | X | Y | H | binary charged labels |
|--:|--:|--:|--:|--:|---|
| 2 |1|1|2|0| none |
| 6 |1|1|2|4| none |
| 10 |2|2|4|6| none |
| 18 |1|3|6|12|19,109 |
| 22 |1|4|9|13|19,199 |

`binary63_certificate.json` stores 450 factorizations and 253 recursive Lucas witnesses. Generation used SymPy, but verification is standard-library exact products, gcd, modular exponentiation, and induction on smaller certified prime factors of p-1. The verifier checks all records. Lucas proof: if a^(p-1)=1 mod p and gcd(a^((p-1)/q)-1,p)=1 for every prime divisor q of p-1, then for every prime divisor r of p, the order of a mod r is p-1; hence r>=p, proving p prime. Exact factoring does not rely on probable-prime acceptance. For both Q values above, Q>2^22+1, hence the large charged vertex belongs to P5 after this closure.

At a=2,6, Y=2 so F(P5)<=(4/3)(1+1/Q)<(8/5)/(1+5^-39). At a=10, Y=4 and binary occupies 3,7,41, so F(P5)<=(12/11)(14/13)(18/17)(1+1/Q)<(32/25)/(1+5^-39). Contradictions. For at most two suppliers, a18,22 already have two binary charges and a further five-source charge, contradiction.

For at most three suppliers, a18,22 leave only the large p as five-side charged vertex. Delete it and its ancestors from P5, leaving a pure ordinary forest S with <=Y-1 labels, disjoint from P2. Let T=2^(Y+1)/5^X. Necessarily T/[V(Q)(1+5^-81)] <= F(S)<T. Exact residual enumeration (`pure_target.py`): starting from empty prefix of f<T, if f>=lower target L record unresolved; otherwise remaining r=Y-1-|prefix| vertices with smallest next x satisfy F(S)<=f/(1-r/x) if x>r, hence x<=r L/(L-f). The same upper bound is automatic if x<=r. Generate all next p=2^h prod J-1 with unused children J, excluding P2 and 5, necessary tests only. At a18, visited 3 states, maximum next cutoff254; at a22, 10 states, max64. Both zero unresolved. This is all-size because the next cutoff is derived from the remaining vertex budget and rational gap. Thus **e>=81 forces at least four ordinary five suppliers**; **e>=39 forces at least three**. Both parities and both siblings included. No global a/e/L/K cap.

## 3. High-charge deletion and local supplier forcing, unlimited supplier count

In any single-five forest with F<2, mark all vertices with w>=W, and delete them and their ancestors. Partition the deleted set into ascending paths choosing deleted children first. Each path starts at a marked vertex whose children (if any) are not deleted. If a start p has a child q, choose one; distinct starts have distinct chosen q. Then p+1>=2*5^W q and path reciprocal mass <=2/(p-1)<=1/[q(5^W-1)]. Since sum 1/q<F(P)-1<1, all such starts cost <=1/(5^W-1). A start without children has p+1=2^h5^w, w>=W. Sum the bound 2/(p-1)<=2/(1-5^-W) * 2^-h 5^-w over h>=1,w>=W; total <=(5/2)/(5^W-1). Therefore ALL high-charge paths together have reciprocal mass <=7/[2(5^W-1)], with no bound on their number or sizes.

In retained forest every row has w<W, hence every leaf is 2^h5^w-1 with w<W. Let B=2^m. Partition into leaf-started paths. Each possible leaf <=B contributes high tail <=2/B. Count a conservative upper number N of possible leaves via necessary prime tests. For each w<W, test first 12 h starting from minimal h with 2^h5^w-1>B; include 2/(2^h5^w-2) for survivors. Remaining h geometric tail bounded by 8/(2^(h_first+12)5^w). This sums ALL high leaf paths and all high suffixes of low-start paths. Denote this tail bound by t(B,W). Delete all labels >B in retained forest. Combined deleted mass <=delta=7/[2(5^W-1)]+t(B,W). The remaining forest consists exactly of vertices surviving both deletions, is downward closed, and has at most as many charged rows as the number of original rows with p<=B and 1<=w<W.

Use (k,W,m,e0,a0,gapbits)=(1,21,52,41,46,43) and (2,28,72,57,64,61). N=68 and 92; exact delta roughly 3.8013e-14 and 1.3364e-19, respectively (decision uses fractions). In both cases lambda*(1+5^-e0)/(1-delta)<2/(1+2^-a0). If at most k low charged rows, a<a0. For small a use section 2 exact closure. At a2,6,10 at least one charge outside the low class because e0-2>k(W-1). Such vertex p>=min(B+1,2*5^W-1)>2^22+1 lies in P5; the same small-Y estimates contradict. At a18/22 for k=1, two binary low charges already contradict. For k=2, both binary charges are low, so all surviving five-side rows are pure. Some charge must lie outside the low class (e0-2>54); at least one five vertex deleted, hence at most Y-1 survive. Residual target L=T(1-delta)/(1+5^-57) and upper T. Run the same pure residual enumeration; 3 and 10 states, zero survivors.

Consequently, for the ENTIRE single-five domain (not just large a):
- e>=41 implies at least TWO distinct charged ordinary labels p<=2^52 with 1<=w<=20. This sharpens the earlier a>=45, p<=2^58, w<=24 result and removes its a premise.
- e>=57 implies at least THREE distinct charged ordinary labels p<=2^72 with 1<=w<=27.

No bound on the total supplier number or charge, no universal leaf/internal-exception bound. Both parities and 8|e sibling. Exact controls reproduced by local_forcing.py.

## 4. Whole-problem-side generalization of charge deletion

For an arbitrary UPN, let R be the set of split odd bases (each supplied by at least two distinct component numerators). Such bases have exponent >=2. Each unsplit odd prime-power component x has full exponent supplied by exactly one numerator. Its unsplit child labels are the full prime powers, so these form a distinct-base forest, each step x' >= 2x-1. Put M(x)=product of powers of split bases in x+1. For T>=2 mark all unsplit rows with M(x)>=T and delete their ancestors. For starts with an unsplit child y, the same distinct-child argument bounds sum of path reciprocal masses by 1/(T-1). Leaf starts have x+1=2^h M, with M>=T R-smooth; their contribution <= 2/(1-1/T) times sum_{M>=T}1/M over R-smooth M. For 0<theta<1 put H_theta=prod_{r in R}(1-r^(-(1-theta)))^(-1). The Rankin inequality gives the latter sum <=T^-theta H_theta, with no bound on number of bases or starts. Thus high-charge deletion cost <= z=1/(T-1)+2 T^-theta H_theta/(1-1/T).

If every positive split charge in unsplit rows is >=T, deleting all such rows leaves a pure distinct-base prime-power forest. Invoke the previously recorded split-supply-20261210 theorem F_pure<2-2^-35 (not freshly rerun due GitHub access). If every split component r^f>=C, since f>=2,
  sum_{r in R}1/r^f <= C^(-(1+theta)/2) sum r^(-(1-theta)) <= C^(-(1+theta)/2) log H_theta <= C^(-(1+theta)/2) H_theta = z2.
For z+z2<=2^-38, abundance F_odd < (2-2^-35)/((1-z)(1-z2)) <= (2-2^-35)/(1-2^-38) < 2/(1+2^-38), exact scalar margin. Therefore a<=37. In particular no a-divergent family with uniformly bounded H_theta, every split component value tending uniformly to infinity and every nontrivial unsplit split-charge product tending uniformly to infinity. Empty charge/split sets interpreted vacuously, sums zero. This is a conditional whole-problem exclusion using earlier pure gap, NOT a uniform bound on H_theta or all split bases. Remaining unbounded H_theta and small charge or component regimes open.

## 5. Replay and storage status

`bash replay.sh` compiled and executed both fixed-point C++ variants and their arbitrary-integer Python continuations, compared stage counts, checked all Lucas certificates, pure residuals, exact local/global margins and general scalar margin. Full replay PASS. Earlier exploratory one/two-charge larger gaps and four-ordinary residual cases are not treated as new proofs; 26 previous four-ordinary candidates not newly reduced this turn. Prior one-charge replay K1,bits43,end46 also completed. No Lean/Lake executable; ArithmeticDraft.lean contains four report-only elementary helpers, uncompiled. No kernel/axiom/official checker/PR or new official closure. Current main/Actions not refreshed because API429; no fallback mutation and no automatic retry. A concise archive and proposed ledger entry prepared locally. On later authorized connectivity resume, read fresh head/ledger, check for concurrent duplicate results and reconcile before nonforce atomic publication.

Sources: previous [one-charge proof](https://github.com/miracleyacchi-lab/open-math-research/blob/99d4000d2e65ba86b277197344949c106fc9e990/Erdos1052/Reports/one-charge-gap-two-supplier-20261210/PROOF.md), [split-supply proof](https://github.com/miracleyacchi-lab/open-math-research/blob/99d4000d2e65ba86b277197344949c106fc9e990/Erdos1052/Reports/split-supply-20261210/PROOF.md), [PR169273](https://github.com/lefttosolve2/open-math-agents/pull/169273), [official target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2), [Erdos1052](https://www.erdosproblems.com/1052). These links are inherited references, not fresh connectivity claims.

Recovery note (2026-12-10): the API429 status above is historical. This proof and the primary two-charge replay source are now recorded after fresh main/official predicate checks. The full original package (both independent replays, full binary certificate, other verifiers and logs) is preserved in the attached research archive.
