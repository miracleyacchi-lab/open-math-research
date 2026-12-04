# Erdős 1052 — root-near doubling tails and a frontier test with unrestricted high-leaf subtrees

2026-12-04 JST. M: mathematical argument; C: exact finite certificates; O: original H2 OPEN. This is a structural reduction and conditional bound on the dyadic valuation of the binary exponent, not an absolute bound for all H2.

## 1. Domain and preceding results

Use exact FiveSupport balance (E):
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P consists of distinct ordinary primes other than 2,5. Write h(p)=v2(p+1), w(p)=v5(p+1). Unique ordinary supply gives disjoint complete rooted forests D2,D5, directed from parent to smaller child. Define X=v5(2^a+1)+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Exact cancellation gives X>=1, 2^Y<5^X<2^(Y+1), and
F(D2)=T_X/(1+2^-a), T_X=5^X/2^Y, F(S)=prod_(p in S)(1+1/p).
This follows as usual from the two complete-tree products and F(D2),F(D5)>=1.

Starting shared ledger dbc23504edbf64779cb02be85280ee46096775fe (2112 lines), LEDGER_SOURCE 415f59307cc1fdff4b94a752a5bb85cc0a4c4b44, verification and saved exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 checked. Target remains Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Read preceding dyadic-root-product/PROOF.md (aba540e0f7a00afc172738b3339bcb4fa2da26a7), mixed-star-frontier/PROOF.md (5392526eab0919309c78aaaec69a87d7e11ac5ed), its primary and independent scripts and verification summary, dense-antichain-obstruction, optimal-phase-basis, and joint-leaf-allocation-20261203.md (bb45f1070655ffbca3b95e59e76698cd75004d2a). This is targeted review, not a line-by-line reproof of every archive. The multiplier-two path idea and leaf-path abundance bound are inherited, including Graham 1989 (https://www.fq.math.ca/Scanned/27-5/graham.pdf). The new contribution is the following partial-core reduction for arbitrary upper tails and arbitrary high-only branches. The public https://www.erdosproblems.com/1052 index still lists OPEN. No literature-wide priority claim.

Throughout Sections 2–5 take k=v2(a)>=32 and e even, 8 not dividing e; write b=v2(e) in {1,2}. Put B=26, R=2^24, XMAX=100, margin m=32. Assume 1<=X<=100 in the certificate. Since a is divisible by 4, the binary source has no direct factor5 and is exactly the product of its ordinary roots. For each true root p, ord_p(2) has 2-adic valuation k+1. Consequently p=1 mod2^(k+1); since k>=3, supplementary quadratic reciprocity for 2 makes 2 a square modulo p, so ord_p(2) divides (p-1)/2. Hence
p=1 mod 2^(k+2).
Also 2^a+1=2 mod3, so one true root is 2 mod3 and supplies the ordinary prime 3 as an immediate child; unique supply makes 3 a mandatory leaf. For e=2 mod4, 13 and7 are forced in D5 by 5^2+1; for e=4 mod8, 313,157,79 are forced by 5^4+1. They are forbidden in D2. The earlier joint-leaf-allocation report already records a high-dyadic exclusion for the former parity branch, so checking that branch here is a separate arithmetic cross-check, not claimed as a new unconditional exclusion.

## 2. Arbitrary-length root-near tails and precise structural condition

In each true-root tree strip the maximal root-near path of unary rows with h=1,w=0 and exactly one ordinary child. Denote the remaining top vertex by p0 (the center), and enumerate the stripped path upwards:
p_j=true root, p_i=2 p_(i-1)-1, 1<=i<=j.
All labels on the path are actual primes outside {2,5}. Thus p_i=1+2^i(p0-1).

If ell is any immediate ordinary child of p0, then p_i=1-2^(i+1) mod ell. At i=ord_ell(2)-1 this would be divisible by ell and strictly greater than ell. Hence
j<=ord_ell(2)-2.                                             (1)
If p0 is a leaf ell, the corresponding formula p_i=1-2^i mod ell for i>=1 gives
j<=ord_ell(2)-1.                                             (2)
These bounds use actual primality, not just a height profile. They extend the preceding Mersenne-child calculation to all actual child primes. Moreover if j>=3 then p0=1 mod5: residues 2,3,4 mod5 reach 0 under at most three applications of p->2p-1, and all later prime labels must differ from5. Thus w(p0)=0. In the leaf-center case with w(p0)>0, p0=4 mod5, so j<=2.

Call a leaf low-height if h(ell)<B. We impose the following **conditional** structural condition (S) only on a tree containing at least one low-height leaf:
- its center is itself a leaf, or every low-height leaf in the tree is an immediate child of its center;
- in the nonleaf-center case, every nonleaf immediate child of the center has h>=B.
All other vertices and subtrees may have arbitrary depth, heights, charges, number of branches or labels. In particular trees whose leaves all have h>=B are completely unrestricted. Condition (S) is NOT proved for all H2. It includes the earlier star class and permits arbitrary pure multiplier-two upper tails and unrestricted high-leaf subtrees with high-height top vertices attached to a center.

We first derive a finite necessary condition under (S) and the actual tail condition
j<=k-m for every tree having a low-height leaf.              (T)
Here T will not be assumed as an a priori bound in the final corollaries; it is forced in those trees by (1),(2) when k is large compared with the relevant leaf orders.

## 3. Exact low-leaf modular budget

The true root congruence and p_j-1=2^j(p0-1) give v2(p0-1)>=k+2-j>=m+2=34 under (T). Thus p0=1 mod2^34 and h(p0)=1. A leaf center would have p0=2*5^w-1 and 5^w=1 mod2^33, which is impossible for 0<=w<=100: ord_(2^33)(5)=2^31 (LTE), and w=0 gives label1. Consequently all centers of trees containing low-height leaves are nonleaf under (T).

For such centers their local factorization implies
5^w(p0) prod_(q immediate child of p0) q = 1 mod2^33.
Normalize odd integers by s(z)=z if z=1 mod4, s(z)=-z if z=3 mod4, viewed modulo2^B. This is multiplicative and maps to 1 mod4. Any immediate child with h>=B has z=-1 mod2^B and s(z)=1. By (S), all remaining immediate children are low-height leaves. Thus
5^w(p0) prod_(ell low-height leaf in its tree) s(ell) = 1 mod2^B.
Multiply across these disjoint trees. Let W be the sum of their center charges. Every actual low-height leaf is counted exactly once; W counts disjoint nonleaf vertices, so W+sum_(all low-height leaves) w(ell)<=X. High-only trees impose no restriction and contribute nothing to this congruence. Writing lambda(ell)=log_5(s(ell)) in the cyclic group 1 mod4 (order N=2^(B-2)), we get the necessary condition
W+sum_(all low-height leaves) lambda(ell)=0 mod N,            (M)
W>=0 and W+sum_(all low-height leaves) w(ell)<=X.
No root-factor product expansion and no restriction on h>=B internal vertices is needed in this reduction.

## 4. Real abundance envelope for arbitrary high-only branches

Every leaf ell has ell+1=2^h5^w. Except 3, every leaf exceeds5 and has h+w odd, since otherwise ell is divisible by3. Let A be the actual set of leaves <=R. They all have h<B because R+1<2^B. By unique supply they are distinct, including mandatory 3.

For any ascending path from x0, x_i>=2 x_(i-1)-1, so (x_i+1)/x_i <= [x_(i-1)/(x_(i-1)-1)]*[(x_i-1)/x_i] for i>=1. Multiplication shows that the abundance along the path is <=(x0+1)/(x0-1)=1/(1-2/(x0+1)). Selecting one child per nonleaf partitions a complete rooted tree into paths starting at distinct leaves.

In each component containing a leaf in A, remove its center and upper pure2 tail. Each low real leaf is direct by (S), so count its exact factor 1+1/ell. All remaining child subtrees have only leaves>R, and are bounded by the path estimate, including any high direct leaves. The center and its upper tail contribute at most 1/(1-2/(p0+1)), with 2/(p0+1)<2^(-33) by Section 3. In every other component all leaves>R, so apply the path estimate to the whole component, irrespective of depth and branching. All high leaves are charged once. There are at most |A| relevant centers. This proves
F(A)<=F(D2)<=F(A)/[(1-S_X)(1-eps)],                         (A)
where S_X is any upper bound on sum_(actual high leaves) 2/(ell+1) with S_X<1, and eps=|A_possible|*2^(-33)<1 counts all possible low real leaf labels.

For our finite relaxation enumerate h=1,...,25 and w=0,...,100, rejecting label<=5, even h+w, forbidden labels from D5, and demonstrated composites. Treat 3 separately. Small labels<=R use exact trial division or an independent sieve. Large labels are rejected only if a strong Miller–Rabin compositeness witness among 2,3,5,7,11,13,17,19,23,29,31,37 is obtained. Retained labels can be composite: admitting them only enlarges the necessary relaxation. In both parity branches there are 30 optional low labels, hence eps=31/2^33, and 76 retained high labels with h<B. There are 1155 composite rejections in each branch. For h>=B the full unbounded smooth grid yields
sum_(h>=B,w>=0) 2/(2^h5^w)=5/2^B.
Thus for each actual X choose S_X to be the minimum of the complete smooth high tail and 5/2^B plus the sum of 2/(ell+1) over retained high labels with w<=X. The complete smooth tail is summed exactly by geometric series. This proves (A) with no bound on h>=B. Since a>=2^k>=2^32>=64, we may use the conservative denominator 1+2^-64. From F(D2)=T_X/(1+2^-a) and (A),
T_X(1-S_X)(1-eps)/(1+2^-64)<=F(A)<T_X.                       (R)

## 5. Exact simultaneous frontier certificate

Equation (M) depends only on distinct low-height leaves and the free nonnegative center charge W. Equation (R) depends only on real low leaves. Thus the following is a necessary relaxation: choose any subset A of the exact low labels including3 with product satisfying (R); allow any subset of retained high labels with h<B; allow W>=0 with W plus the selected leaf charges <=X, and require the total residue (M) to vanish. Ignore all signs mod4, assignments to centers, other internal vertices' charges, and exact source factorization. All omitted conditions are relaxations, not extra restrictions.

Primary audit uses a min-cost 0/1 DP on residues in Z/NZ, starting with cost0 at residue0 and infinity elsewhere. For each high candidate (lambda,w), update d(r)=min(d(r),d_old(r-lambda)+w). Allow W=0,...,100 by minimizing shifted costs. Enumerate low subsets with integer cross multiplication of (R), using only sound positive-product and charge pruning. Independent audit uses a sieve instead of trial division, a different bit-lift discrete logarithm implementation, exact charge-indexed bitsets with descending 0/1 cost updates, and rational DFS instead of the primary integer stack. It verifies all 200 rows against primary counts. Both check the same mathematically proved relaxation; neither finite computation is a proof of (E) or of unbounded-X claims.

The results are:
- e=2 mod4: 126054 low enumeration nodes,24175 real candidates,115 joint candidates across all X=1..100. Surviving X only 67,73,76,79,98. In particular all X<=66 excluded under (S),(T). This parity check is not counted as a new unconditional H2 exclusion.
- e=4 mod8: 142198 nodes,27269 real candidates,202 joint candidates across all X=1..100. Surviving X only 73,76,79,86,92,98. In particular all X<=72 excluded under (S),(T). Prior mixed-star proof checked X<=51 at depth1; the new domain allows arbitrary upper tails whenever (T) holds and arbitrary qualifying high-leaf subtrees. No assertion every one of the 94 rejected X is a newly ruled-out numerical class independent of structure.
All surviving rows are merely relaxation survivors, not actual prime forests or solutions.

## 6. Conditional k bounds without imposing a tail-length cutoff

Let Q_X be the maximum retained low-height candidate label with w<=X, including3 (computed by audit; certainly Q_X<=2^25*5^X-1). For any actual E with X in the certified exclusion set of its parity, (S) implies that if k>=32, some relevant tree violates (T), so j>k-32. By (1),(2), j<=Q_X-2. Hence k<=Q_X+29, and in all cases
**k<Q_X+32<=2^25*5^X+32.**                                   (K)
This is a genuine conditional bound on the dyadic valuation k of a, with no bound assumed on j or the number of vertices. It does NOT bound the odd part of a. For a=2^k under these hypotheses, it gives the finite absolute cap a<2^(Q_X+32). The prior joint-leaf-allocation result forced a=2^k in the high-dyadic e=4 mod8 classes X in {20,21,24,33,39,45,51}; for those classes, conditional on (S), this supplies an absolute a cap even allowing arbitrary high-only trees. Some of those classes have stronger existing exclusions; do not re-count them.

More precise necessary alternative for k>=58: if (S) holds and the finite frontier excludes X, a long-tail component has j>=k-31>=27. Every low-height leaf in it is mixed (w>=1), since a pure Mersenne leaf with h<B has ord_ell(2)=h<=25 and satisfies (1) or (2). A mixed leaf-center cannot have j>=3 by the mod5 argument, so the center is nonleaf, w(p0)=0, p0=1 mod5. Every immediate child ell satisfies ord_ell(2)>=j+2>=k-29, thus ell+1>=k-27. For each low-height leaf in this component,
**k<=2^25*5^w(ell)+27, w(ell)>=1.**
In particular if every relevant tree satisfying (S) either contains a pure low-height leaf or has a charged center, then k<=57 on the certified X classes. This consequence uses actual primality and excludes the long-tail alternative in that narrower class. It is not a proof that such a component must occur or that (S) holds in arbitrary forests.

For actual H2 the remaining alternatives include a violation of (S) (a low-height leaf below a center child, or a nonleaf immediate child of the relevant center with h<B), the long mixed-leaf tail just described, and X outside the tested/excluded set. X may grow without bound. No unconditional a,e,X,depth or k cap claimed.

## 7. Reproduction and verification status

Executed both Python 3.13.5 programs locally with NumPy 2.3.5 for the primary. All 200 rows matched the independent implementation. Each program executed once in this turn; no claim of a second identical full rerun.
- audit.py: exact executed source Git blob e706a37a9a647b857944c331e82946cb09d510b6; corrected remote commit 4843a3cae74379a3a86b510f39188c79fedf28d0 restores a final logarithm assertion omitted during transcription. Exact readback matched local git hash-object.
- independent.py: exact executed source commit f102b15922cd96d4764cd63bd66c3dc9ef0ac56a, blob 19fe4d0dfbcd711b330e7ea1df74b0421d40a8aa.
- verification_summary.json: commit f004a6fd2c11a0b00a0584ee87c93631352926bc, exact local/readback blob 0ff2791db77a8a966629a44d96282e070b4be728. Contains counts, all nonempty real rows, and SHA256 of complete outputs. Full raw outputs retained locally (verification.json blob 73dd3d855d40c853bd0df86ea9562d690827e3f8; independent.json blob dd4bcb7088f3b5cb1090d60f0c43fad88e72fc26), not claimed uploaded as separate GitHub files.

Reproduce:
python audit.py > verification.json
python independent.py > independent.json
sha256sum audit.py independent.py verification.json independent.json
Compare with verification_summary.json. Large retained candidates are not primality certificates; exact rejected composites and relaxation inclusion suffice. No actual H2 solution generated.

Prior CI checked by GitHub API: run47316042987 at db305e1f990cfe901d71c048fc266e16e54db652 (PhaseBasisArithmetic import) completed success; run47334848329 at a7b328afcab6b8d3f437701df37fd732d517afa2 (StarFrontierArithmetic import) completed success. This refers to the earlier active arithmetic modules, not Lean verification of the new forest theorem or finite DP certificate. Local lean/lake unavailable; no new Lean kernel or axiom acceptance asserted. No official submission, assignment/lease change or old-repository write. Original H2/#1052 remain OPEN.
