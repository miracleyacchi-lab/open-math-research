# Erdős 1052 — opposite-sign frontier replacements in incomparable exact forests

2026-12-05 JST. M mathematical proof; C exact executed finite regressions; P elementary Lean candidates; O original H2 OPEN.

## 1. Domain and provenance

Use E: (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p, a,e>=1, finite distinct ordinary primes outside {2,5}. Unique ordinary supply gives complete downward forests D2,D5. Write h=v2(p+1), w=v5(p+1), F(S)=prod_(p in S)(1+1/p), c=v5(2^a+1), X=c+sum_D2 w, Y=sum_D5 h. Then
(1+2^-a)F(D2)=5^X/2^Y, Y=floor(log2(5^X)), F(P)<2.
Throughout this report compare TWO actual binary source forests D,D' at the SAME actual X, a<a', not assumed nested and not required to have equal e. The same X fixes Y. Hence for their downward-closed intersection I, A=D\I, B=D'\I, and E0=2^a,
**F(B)/F(A)=(1+1/E0)/(1+2^-a')**, so 1<F(B)/F(A)<1+1/E0. (E1)
We focus on incomparable supports, meaning A and B are both nonempty.

Starting ledger ee37416ddf21964b7ec1a2afa4b6681e7dcfa68f (2448 lines); source pointer 2af18641bc79b67323f67bc34727402349b5560e, VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb, exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 read. Original target unchanged. Read shared-frontier-ray-gap 79cbb39d346803f074777d37a10275bf7c46b122, stable-source-cores be7e7f6585e43989c027c27a02ad9328917d2ec1, close-inclusion f5ae1c1a39c56ceb4ead9546f5f5d33cbf9396ff, signed-child-cap a2dd23988902b5d30ef85bd253d78c4453aa4735, support-antichain, transfer-spacing, two-path-witness and targeted earlier ray/overlap records. Not an exhaustive archive reproof or literature priority assertion. Public https://www.erdosproblems.com/1052, Formal Conjectures 1052.lean and https://lefttosolve.com/p/Erdos1052.erdos_1052 checked OPEN. Previous tail envelopes and source cancellation are inherited, not counted as new. New: quantitative two-sided symmetric-difference separation, signed pairing of differing frontier paths for arbitrary branching, pure unary replacement impossibility at one shared anchor, opposite replacement scale bound independent of ray count. No external analytic theorem.

## 2. Tail bounds and an unrestricted two-sided minimum disagreement

Inherit from shared-frontier-ray-gap the reciprocal tail majorant for any actual complete forest S:
sum_(p in S,p>M) 1/p <= U(M) = sum_(h>=1,w>=0) min(2/M,4/(2^h5^w)),
M>=2. For W0 least integer w with5^w>2M, H_w=floor(log2(floor(2M/5^w))), exact U=sum_(w<W0)[2H_w/M+4/(2^H_w5^w)]+5^(1-W0). U tends to0. Path partition of whole forest starts at distinct leaves with ell+1=2^h5^w, and each path has p_next-1>=2(p-1). This proves the majorant independently of number of leaves, branching, or total transfer. For any subset J of S supported on labels>M, even if not downward closed,
F(J)-1<=F(J) sum_J 1/p <=2U(M).
If sum_S w<=K and M=2^m, another bound is U_K(M)=2(pi(m)+K+2)/M. Indeed at most K mixed leaves, at most pi(m) pure leaves of exponent<=m (Mersenne-prime exponents prime), higher pure leaf paths total <=4/M. Both bounds can be used, taking their minimum.

Let p=min(A union B). Let M>=2p be any integer with 2U(M)<=1/(3p), or the analogous bound with U_K for K>=X. Then
**min A <= M and min B <= M.** (MIN)
Proof: if p in A, F(B)>F(A)>=1+1/p by E1. Therefore B cannot be supported entirely above M. If p in B and p<=E0/2, E1 gives F(A)-1>(1/p-1/E0)/(1+1/E0)>=1/(3p), so A cannot lie entirely above M. If p in B and p>E0/2, every old label is <=E0+1<2p+1, and since p,E0 integers with E0 even, E0+1<2p. A is nonempty, proving the claim directly. No assumption on the structure of either symmetric difference, root count, or any common fixed skeleton.

Thus two incomparable actual forests at fixed X cannot have their first lost and first gained primes at arbitrarily separated scales relative to the computable function M(p). This concerns actual differing vertices, not just shared leaves.

## 3. Path pairing after cancelling the entire intersection

A and B are upward-closed within their respective forests: if a parent is in I, every child belongs to I. Partition A into disjoint ascending paths by selecting one child IN A at every vertex having such a child; analogously B. Every path begins at a minimal new vertex p, whose ordinary children, if any, are all in I. If it has common children, select one of them as its anchor b. Such b is a root of I: any parent of b in I would duplicate its supply in that forest. Unique supply ensures each anchor selected at most once in either forest. Pair A and B paths selecting the same anchor. An unanchored path (its first vertex is an actual new leaf) receives a separate tag; if a tag has no path on one side use the empty path with product1. Thus every vertex of A and B appears exactly once, and
F(B)/F(A)=prod_tags R_b, R_b=G'_b/G_b,
where G_b and G'_b denote the respective path products. This construction permits arbitrary branching, mixed multipliers and number of siblings above the first vertex. For a paired nonempty tag let p<q be the two first labels in increasing order. They are distinct because A and B disjoint.

### 3.1 Sharp local ordering tests

The path starting at p has G_early>=1+1/p; any path starting at q has G_late<=(q+1)/(q-1). If q+1>=4(p+1), then
**G_early/G_late >=1+1/(2p).** (G2)
Indeed (q+1)/(q-1)<= (4p+4)/(4p+2), so the ratio is >=(2p+1)/(2p).
For an unpaired path with first label p the analogous ratio to the empty path is >=1+1/p (G1).

If q=2 mod3, the next actual prime on its ascending path, if present, cannot be 2q-1 (a multiple of3 greater than3). Its multiplier is an even positive integer, so is >=4. Therefore the inclusive path bound from q improves to
G_late <= (q+1)/q * (4q)/(4q-2) = 2(q+1)/(2q-1).
This is also valid when the path consists only of q. If q+1>=2(p+1), then G_late<=4(p+1)/(4p+1), giving
**G_early/G_late >=1+1/(4p).** (G4)
This does not require the later path to be pure unary: its first multiplier beyond q may include ordinary siblings.

In particular the ordering and one of these gaps always hold when BOTH first rows are pure unary over the SAME common anchor b, meaning their only ordinary child is b and w=0. If b!=3, primality forces each multiplier's dyadic exponent to have the same parity: odd if b=1 mod3, even if b=2 mod3 (otherwise the parent >3 would be divisible3). Distinct exponents differ by >=2, giving G2. If b=3, both parents are2 mod3 and distinct exponent difference>=1, giving G4. This handles the exceptional 3-supplier without assuming all labels are1 mod3.

For arbitrary first rows which do not meet any gap test, they must be a nonempty pair with q+1<4(p+1), at least one first row not pure unary. Such a pair is a concrete near-scale competing-parent event over the same shared child. It is not asserted that its actual product ratio has a uniform gap. This is an essential distinction.

### 3.2 Exact global cancellation

Let p be the smallest label of A union B and take its tag. If it meets G1/G2/G4, write k=1,2,4 for its respective gap constant, so either R_b or 1/R_b is at least1+1/(kp), the side with the earlier first label having larger abundance. Put P_+=prod_(R_b>1)R_b and P_-=prod_(R_b<1)1/R_b. Equation E1 gives P_+/P_- between1 and1+1/E0.

If the earliest tag has negative sign (old side larger), P_+>=1+1/(kp), strictly because P_+>P_-. If earliest tag has positive sign and E0>kp, then
**P_--1 > eps = (1/(kp)-1/E0)/(1+1/E0)>0.** (C)
The same weaker eps works for earliest negative sign whenever E0>kp. Each factor of P_+ is <=its NEW path product, each of P_- <=its OLD path product. The contributing paths in a given sign class on that side are vertex-disjoint subsets of the actual forest. If every opposite-sign tag had all its first labels>M, the corresponding product would be <= the abundance of a subset supported above M, hence excess <=2U(M) (or 2U_K). Therefore if 2U(M)<=eps, some OPPOSITE-sign tag has a first label<=M. The sign is opposite to that of the earliest tag. For earliest negative sign one can instead use eps=1/(kp) without any E0 threshold.

This proves an all-shape dichotomy: for an incomparable same-transfer pair, either the earliest discrepancy is a near-scale competing-parent pair for which the local gap tests fail, or its actual signed contribution must be balanced by a distinct opposite-sign tag within the above effective scale, unless its magnitude is already at the old source-correction scale (E0<=kp with earliest positive sign). In the near-parent alternative no claim of opposite product sign is made. In the small-scale gap alternative no requirement on the shapes or charges above the first vertices. No uniform bound on number of tags used.

## 4. Pure unary symmetric differences: two opposed replacements are mandatory

Assume a>=6 and A,B both nonempty, and every vertex of A union B is pure unary (exactly one ordinary child and w=0). Common I may have arbitrary size, depth, and branching. Then the path decomposition consists of chains extending distinct common roots b; all paths are paired by these anchors, with possible empty paths. Every nonempty pair satisfies a gap test, as in 3.1.

Every true old root P above a lost vertex is itself in A, hence pure unary. It cannot be the sole factor of 2^a+1 with direct5 absent: primality of 2^a+1 forces a power of2, so a>=6 implies a>=8 even; its odd successor part 2^(a-1)+1 is divisible3 and greater than3, contrary to the pure unary row identity. Therefore any such root has source cofactor >=3.

For the earliest tag of type k=1 or2, p<=(E0+1)/3, since p is the smallest differing vertex and A contains a vertex under one of these old roots. This gives kp<=3E0/4 for E0>=64. If the paired first vertices use anchor3 and type k=4, the old chain supplies3 internally, so its true root cofactor cannot contain3. It is at least5 (direct5 or another ordinary root >=7), hence p<=(E0+1)/5 and 4p<=7E0/8. We may classify both pure first rows over b=3 using k4 even when G2 is also available. All cases satisfy E0>kp and
eps=(1/(kp)-1/E0)/(1+1/E0)>=1/(64p).
For k1,2 use kp/E0<=3/4 and 1+1/E0<=2, giving >=1/(16p); for k4 use <=7/8 and same denominator, giving >=1/(64p).

Consequently **every such incomparable pair has at least TWO distinct common anchors with opposite signs of their extension-product comparisons.** More precisely some opposite-sign tag has its earliest differing label <=M whenever 2U(M)<=1/(64p). Since ALL paired path gaps are signed by the earlier label, this opposite tag has its earlier differing label in the opposite forest to the globally earliest differing label.

In particular at fixed transfer, two different actual supports with smaller a>=6 cannot be obtained by replacing just ONE pure unary ancestor chain by another at the same fixed common anchor (both old and new differences nonempty), even if all other common vertices have arbitrary branching and all chain lengths/heights are unrestricted. Nor can every changed chain have its first new prime earlier in the same forest. One-sided pure extensions (nested supports) are not excluded by this theorem; previous inclusion results concern those separately.

A concrete nonnested class: a family obtained from a fixed finite downward core by adding arbitrary pure unary paths at its root vertices, with the same actual X. For any two incomparable supports with a>=6, at least two distinct common anchors (after common-path cancellation) have opposed changes. This also applies to any family in which all exceptional (mixed, branching, leaf) vertices of the symmetric differences eventually disappear into a common core. Existence of such a finite core is NOT established for all H2. Even this pure-path family may have many mutually compensating changes; no finiteness theorem for unrestricted multi-anchor replacements is claimed.

## 5. Explicit scale bounds independent of path count

One can compute M by the exact rational U formula until the required inequality holds. Here are simple closed upper cutoffs. Write b=bitlength(p)=floor(log2 p)+1, b>=2. For M=2^m the exact U formula gives U(M)<2(m+3)^2/M: W0<=m+1, H_w<=m+1, each geometric summand<4/M and final term<5/(2M). Take
m=b+2 bitlength(b+1)+16, M=2^m.
Then m+3<=10(b+1), and 2U(M)<400/(2^b 2^16)<1/(64p).
Thus both MIN and pure opposite-sign comparison have an explicit sufficient cutoff
**M < 2^19 p (b+1)^2.** (U)
This bound is very conservative; using exact U gives smaller cutoffs in the audit table.

For actual cross charge at most K on each forest (take K=X), use U_K. Put t=b+K+10, l=bitlength(t), m=b+l+12. Then m+K+2=t+l+4<=3t, so 2U_K(2^m)<=4(m+K+2)/2^m<12/(2^b 2^12)<1/(64p). Therefore the improved explicit upper cutoff is
**M < 2^14 p (b+K+10).** (UK)
Both inequalities permit arbitrarily many paths, since the tail estimate comes from distinct smooth leaves of the WHOLE actual forest rather than a fixed number of changed chains. These are upper bounds on the size of a compensating differing prime, NOT on a,e, or X.

## 6. Executed verification and scope

Primary audit.mjs commit 44716c7eea4a4d4b9cfb16e5dd705ecee8985fa0, exact readback blob 191df1742572f25f3e83637175e23e00f0c4eb6e; verification.json commit 93979b31952e3dc43e2bf91f9954ae55a3d09202 blob 4b347e66e4d8b663f873f569f67d36cfc544977b. Two actual identical BigInt runs:3498 exact trial-division tests,311 complete local distinct-prime trees F<2 through7000,2801 forest pairs,5602 path-product checks,802 paired and6232 unpaired tags,542 wide-gap and187 three-gap cases,73 near-parent cases,214 pure-first pairs,6961 exact signed local gaps. Finite genuine binary-source scan a=2..38 retains5 binary-only compatible sources, rejects32, one same-X pair (a2,a6) nested; ZERO incomparable same-transfer pairs and ZERO actual cancellation/source-minimum tests. Explicitly retained zero counts, no new actual H2 solutions or successful numerical test of an actual incomparable pair. 11990 constructed exact rational cancellation/cofactor controls and14 tail threshold tests.

Independent independent.mjs commit 5ba0f95eef1f8db2ba9071962fd4aedcbc4f8d9d, blob 6c9aa677c88b3563c521d0ed797804e0ab3f02c3; independent.json commit 785a8ff418c1efeaa63c7674e614f3de98210534, blob b5e819b815b19a3852af27f3da524936aa98f89b. Two actual identical runs: independently sieved all primes through2000000; 51 prime anchors<=250,246 pure prime words (<=4 edges, heights1..7, labels<=2000000),879 pairs after common-prefix removal,500 genuine two-nonempty suffix replacements (122 anchor3 and378 other), all gap checks pass. 10000 arbitrary later even-multiplier controls (integer models),3000 universal closed cutoff tests,3000 bounded-charge cutoff tests,2696 opposite-minimum algebra checks,9000 cancellation-cofactor arithmetic checks. Finite exact regression only; no proof by testing and no claim these paths form full E. Both audits and outputs read back.

Reproduce node audit.mjs > actual.json; cmp verification.json actual.json; node independent.mjs > independent-actual.json; cmp independent.json independent-actual.json.

Five elementary arithmetic Lean candidates ResearchVerification/Erdos1052/OpposedFrontierArithmetic.lean, source commit21c7f56450478ec75757e77c05dedf1317efe138 blob2cfcdb19e521b277d23f728753514f1ae1c27223, active import7f7fa902be9b971c0027aced557ebc31c521717f immutable root blob9c615b510a9336ee857fc52a51d913e90616b48c. These formalize cross-multiplied gap comparisons, cancellation algebra and cofactor inequalities only. Local lean/lake/elan/leanchecker absent (command-v checked). No new formal acceptance until exact CI evidence; prior run47487412418 independently confirmed failed, as recorded in previous ledger. Current verification status separately recorded.

O. Original H2/#1052 OPEN. The unrestricted minimum-disagreement bound and local pairing theorem constrain arbitrary nonnested comparisons at fixed X; single-anchor pure replacement excluded. Multi-anchor opposed changes, arbitrary changes at mixed/branch/leaf rows, and unbounded-X cases remain. No uniform absolute upper bound on a,e,X or complexity; no progress percentage increase. Only new shared repo main written; no official checker/submission, old-repo writes, assignment/lease/beat/note changes.
