# Erdős 1052 — binary carry bounds for unit cores and arbitrary-depth dyadic frontiers

2026-12-04 JST. M = paper derivation, C = executed exact finite certificates, O = original H2 remains OPEN. No assumed absolute upper bound on a,e, size of the ordinary support, or forest depth.

## 1. Domain and provenance

Use exact E:
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
with a,e>=1 and P finite distinct ordinary primes other than 2,5. Ordinary valuations give unique incoming supply and strictly decreasing child labels; D2,D5 are disjoint complete rooted forests. Put h=v2(p+1),w=v5(p+1),c=v5(2^a+1), X=c+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Exact source cancellation gives 2^Y<5^X<2^(Y+1), X>=1 and F(S)=prod_(p in S)(1+1/p)<2 for every ordinary subcollection.

Starting ledger dbc23504edbf64779cb02be85280ee46096775fe (2112 lines); source pointer 2af18641bc79b67323f67bc34727402349b5560e, VERIFICATION.md bcec3ec0a1c0ed584594f683baf2ca583a594cfb, exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 retrieved. Original target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 unchanged; goal uniform absolute cap on a. Compared dyadic-root-product/PROOF.md aba540e0f7a00afc172738b3339bcb4fa2da26a7, mixed-star-frontier/PROOF.md 5392526eab0919309c78aaaec69a87d7e11ac5ed and its two programs/summary, dense-antichain-obstruction/PROOF.md 808e0fcf4be5b3c7fbdc716c6f307374b333b5e0, earlier signed cut, cumulative path, order and abundance records. Targeted continuity audit, not exhaustive archival reproof or literature-wide priority claim. Public https://www.erdosproblems.com/1052 search index marks OPEN; direct page retrieval restricted. No new analytic external theorem. Use elementary binary carrying, quadratic reciprocity, the inherited squared root-product congruence, and Graham-type path abundance.

## 2. Positive integer carry lemma

Let r_i be distinct odd integers >=3 and d_i positive integers. Put r=min r_i, d=min(r_i+d_i), S=sum_i 2^(r_i+d_i), V=v2(S). Then
**d <= V <= max(d,2d-r-2).**                               (1)

Proof. If V=d there is nothing to prove. Otherwise take the original powers of two whose exponent is <V. Their sum is nonzero and divisible by 2^V. Merge two equal powers of two into the next power, proceeding from lowest exponent upward. A marked original term of exponent d must undergo V-d successive merges to reach exponent V; at each merge the other term represents a nonempty disjoint set of original terms. Thus there are at least V-d+1 original terms of exponent <V. On the other hand each such term has r_i<=V-2 (d_i>=1); distinct odd r_i>=r give at most floor((V-2-r)/2)+1 <= (V-r)/2 terms. Hence 2(V-d+1)<=V-r, or V<=2d-r-2. This is valid without a bound on the depths d_i or the number of terms. It uses oddness and distinctness, not a conjectural bound on prime gaps.

## 3. Arbitrary branching unit core

A nontrivial complete pure ordinary tree (all w=0) is called a unit-core tree here if every INTERNAL vertex has h=1, and the number of its direct leaf children is even (possibly zero). Thus the ordinary row is p_v=2 prod_child p_c-1, not necessarily a unary row. Leaves have labels 2^(r_i)-1 prime, so r_i are distinct primes. If every leaf is replaced by -1, each internal vertex evaluates to 1. Conversely if the truncated root is 1 in a pure tree, then h_root=1 and the product of truncated child labels is 1, so each has absolute value 1. Nonleaf truncated labels cannot equal -1 (the multiplier and odd child product are nonzero), so induction gives the unit-core conditions.

For a subset A of the leaves let Anc(A) be the union of their INTERNAL ancestors. Replacing each leaf by a formal variable X_i-1, induction gives the exact multiaffine polynomial at the root
p(X)=1+sum_(A nonempty) (-1)^|A| 2^|Anc(A)| prod_(i in A) X_i.
Indeed the even number of direct leaf factors removes their constant signs; all internal child polynomials have constant1; each nonempty term receives a factor2 at an internal ancestor in the union. Evaluating X_i=2^(r_i) gives
**p-1=sum_(A nonempty)(-1)^|A| 2^[sum_(i in A) r_i+|Anc(A)|].** (2)
The singleton exponents are r_i+d_i, where d_i is the depth from root to leaf. All terms of order >=2 have exponent >=d+r, d=min(r_i+d_i), r=min r_i, since Anc(A) includes the ancestors of each chosen leaf and at least one additional leaf contributes >=r.

Suppose r>=3 and let d_r be the depth of the unique smallest-exponent leaf. By (1), V=v2(sum singleton powers) obeys V-d<=max(0,d-r-2)<=max(0,d_r-2). Thus if d_r<=r+1, then V<d+r. All nonlinear terms are divisible by 2^(d+r), so they cannot affect the first nonzero binary digit:
**v2(p-1)=v2(sum_i 2^(r_i+d_i))<=r+d_r+max(0,d_r-2).**         (3)
No bound on OTHER leaf depths or on the number of branching nodes. In particular d_r=1 gives exactly r+1. For d_r>=2 the upper bound is r+2d_r-2. If the smallest leaf is 3=2^2-1 and is a direct child, singleton exponent3 is unique minimum, every other singleton >=4 and every nonlinear term >=5; then v2(p-1)=3.

In exact E let a=2^k u with u odd, k>=3. For every binary root p, ord_p(2) has dyadic valuation k+1. Thus p=1 mod8, (2/p)=1, and ord_p(2)|(p-1)/2, so v2(p-1)>=k+2 and h_p=1. In particular the actual root supplying3 cannot be a pure unit-core tree (3 is direct by the argument below). For other pure unit-core roots, r>=3, (3) gives r>=k+1 when d_r=1, and
**r>=k+4-2d_r** when 2<=d_r<=r+1.                           (4)
Equivalently small r forces the smallest leaf deep, unless k is bounded by these explicit quantities. If d_r>r+1 the separation of higher terms is not proved, and (3)/(4) is not asserted there.

For any unit-core subtree all of whose leaf exponents are >=B, (2) or the recursion gives internal root=1 mod2^B, independent of depth. This will provide a sufficient condition for the residue-neutral attachments in the next theorem.

## 4. Arbitrary-depth frontier theorem

Assume actual E, e>=41, e=4 mod8, a=2^k u, u odd, k>=20, 1<=X<=51. In H2 the displayed dyadic exclusions imply k>=20 in the branch 4|a. Use B=26, R=2^24, K=20, N=2^(B-2).

Define J to be the product of ALL immediate ordinary children of binary source roots, J_int the product of those children which are NONLEAVES, and J_leaf the product of those which are leaves (nonroot leaves at depth1 only). Products empty=1. The main theorem makes the structural assumption:
**Every binary leaf at depth >=2 has label >R.**             (A)
There is no restriction on the depth, count, smooth valuations or branching of the remaining vertices. Define s(z)=z or -z, whichever is 1 mod4 for odd z. This sign-normalization is multiplicative. Define lambda(z) as the unique residue 0<=lambda<N with 5^lambda=s(z) mod2^B. Existence and uniqueness follow from v2(5^(2^j)-1)=j+2. The aggregate log c_int=lambda(J_int) is distinct from the direct source five charge (which is zero in this branch).

**Theorem.** Under (A), necessarily X is in {17,20,27,30,33,39,51}. For the seven cases the following upper bounds on v2(s(J_int)-1), together with lower bounds on the cyclic distance of c_int to 0, hold:
X | max v2(s(J_int)-1) | min cyclic distance
17 | 11 | 13083
20 | 10 | 38633
27 | 11 | 7376
30 | 18 | 581
33 | 15 | 188
39 | 18 | 6
51 | 22 | 11
In particular, (A) AND J_int=+1 or -1 mod2^23 is IMPOSSIBLE, for all k>=20, arbitrary odd u, arbitrary depth, number of leaves and ordinary label sizes. Equivalently an actual balance in this branch must have either a buried leaf <=2^24 (depth>=2) or a nonleaf-child aggregate which is not +/-1 mod2^23. This strictly extends the earlier star case: stars have no buried leaves and J_int=1.

### 4.1 Exact root and small-prime obligations

For high k no factor5 divides 2^a+1. All binary roots p=1 mod2^(k+2), h=1 as above. Let W=sum of their w. Write p_i=1+2u_i, each u_i divisible by 2^(k+1). The inherited second-order product congruence follows from
prod(1+u_i)-1-(prod(1+2u_i)-1)/2
being divisible by 2^(2k+2) via elementary symmetric sums of degrees >=2. Since prod p_i=2^a+1 and a-1>=B, it gives
**5^W J=1 mod2^B.**                                        (5)
In particular W+lambda(J_int)+sum_(direct leaves) lambda(p)=0 modN.

Both a and e are even, neither source divisible3; exact capacity at ordinary target3 permits exactly one ordinary row congruent -1 mod3. Since prod binary roots=2 mod3, that row is a true binary root and supplies3 as direct child. All other ordinary labels except3 are 1 mod3. Thus every nonroot binary leaf other than3 is 2^h 5^w-1>5, h+w odd. The mandatory five-source tree 313->157->79 (5^4+1=2*313, e/4 odd) excludes all three labels from D2. These properties hold irrespective of deeper topology. Direct child3 has h=2,w=0.

### 4.2 Why low leaves give exactly the same necessary real interval as for stars

Let A_low be the set of NONROOT binary leaves <=R. Under (A) these are precisely direct child leaves <=R. This definition excludes any root which is itself a leaf. Such a root must be charged because h=1 and an uncharged leaf root would be1. In particular A_low contains3. Let F_A be its abundance product.

Call a root tree charged when it has any positive w anywhere; there are at most X such trees. Remove only their true root vertices from the real abundance product; sorted distinct root labels satisfy p_i>=1+i*2^(k+2), giving their total factor product <=1/(1-H_X/2^(k+2)), H_X=sum_(i=1)^X 1/i. This uses the finite complement-product inequality and is valid even if a removed root was a leaf <=R.

For each remaining uncharged whole root tree, at least one leaf exceeds R. If there is a nonleaf immediate child this follows from (A). Otherwise the tree is a pure star: h_root=1, J_component=(p+1)/2=1 mod2^(k+1); Mersenne leaves all -1 mod4 and their count even. Their exponents are distinct, so v2(J_component-1)=min leaf exponent >=k+1>=21. Exponents21,22,24 are composite, 2^23-1 composite, hence all such leaves exceed R. An uncharged root with no children is impossible.

Partition the remaining forest into upward leaf paths, selecting a HIGH leaf path through every uncharged whole root. All A_low leaves are direct: after charged roots are removed they are isolated, and under uncharged roots they can be left as singleton paths because the selected high path covers the root. Consequently no low leaf is counted with an uncontrolled ancestor. On any high leaf path starting p, parent >=2child-1 gives factor product <=(p+1)/(p-1)=1/(1-2/(p+1)) by telescoping. All high starting leaves are distinct, regardless of depth. For h>=B, the sum over ALL smooth labels of 2/(p+1) is 5/2^B by geometric series in h,w. For h<B, retain every candidate with w<=X, p>R passing exact necessary congruences and strong Miller-Rabin tests (failures give sound compositeness witnesses; retained labels need not be certified prime). Define S_X as 5/2^B plus the corresponding sum 2/(p+1). This is an upper bound, including high leaves buried in any subtree, not just immediate children.

It follows that
F_A<=F(D2)<=F_A/[(1-S_X)(1-H_X/2^(k+2))].
Exact cancellation gives F(D2)=T_X/(1+2^-a), T_X=5^X/2^floor(log2(5^X)). Using k>=K=20 and a>=2^K>=2K, get the rigorous finite necessary interval
**T_X(1-S_X)(1-H_X/2^(K+2))/(1+2^(-2K)) <= F_A < T_X.**       (6)

### 4.3 Exact modular relaxation, now with arbitrary J_int residue

Enumerate all possible nonroot low leaf labels and every high candidate with h<B,w<=51. For fixed X and low subset including3 satisfying (6), let z=total low w and r=-sum_low lambda(p) modN. A genuine direct high leaf with h>=B contributes lambda=0, even if w>0. Ignore its positive charge and ignore all charges within nonleaf-child subtrees. These omissions only enlarge the remaining budget X-z. For direct high leaves with h<B each label can occur at most once by unique supply. Permit an arbitrary subset of the retained high candidates, each with cost w and log shift lambda. Then permit any W>=0 with total cost including W <=X-z; W contributes shift W. Do NOT include buried high leaves mandatorily in the congruence; only actual immediate children appear in (5). The arbitrary subset relaxation contains all actual direct high leaf sets.

Let d[v] be minimum cost of this high subset plus root charge at residue v modN (infinite for unavailable). It is computed by ordinary cyclic 0/1 min-cost DP followed by a nonnegative root shift 0..51. For each low subset the exact necessary condition is
**d[(r-c_int) modN] <= X-z.**                               (7)
The corresponding numerical feasible c_int values are r-v with d[v]<=X-z. Root primes, sign parity beyond normalization, descendant charges and exact factorization are not asserted by this test.

frontier.py enumerates all low subsets using exact rational products and suffix pruning, then computes (7) for arbitrary c_int. The cyclic nearest-neighbor distances to sorted allowable v give the exact relaxed minimum distance. To compute max possible v2(c_int), test for each j=1..24 whether some allowable v equals r mod2^j; projections are nested, so the last successful j is the maximal valuation, or 24 if zero. All zero residues are excluded. For nonzero c_int, LTE gives v2(s(J_int)-1)=2+v2(c_int), proving the table. projected.py independently constructs charge-indexed cyclic integer bitsets modulo 2^(V+1) for each claimed maximum V. It re-enumerates all low subsets via integer cross multiplication and Eratosthenes, and verifies NONE is reachable at precision V+1, with at least one reachable at V in the relaxed test. Both methods retain composite high candidates whenever a witness is not found. No assumption of depth or size cutoff in actual ordinary labels.

## 5. Structural corollaries

The main theorem rules out any shape satisfying (A) for which all nonleaf immediate-child subtrees have top labels +/-1 mod2^23; the product then has that residue. In particular pure unit-core attachments with all leaf exponents >=25 qualify, even with arbitrary internal depths and numbers of branches. A binary forest whose charged root trees have only direct leaves or such high pure unit-core attachments, and whose pure root trees are stars or unit-core trees satisfying d_r<=r+1 and 2d_r<=k-17 for their smallest-exponent leaf, is excluded in the stated range. Indeed (4) gives r>=21 for d_r>=2, while d_r=1 gives r>=k+1>=21. Actual Mersenne primality then gives r>=25 as above. No pure component with direct3 is possible in high k by (3)'s separate r=2 case; if 3 occurs in a pure tree it is direct from a true root. Every nonleaf immediate child of a pure unit core is itself a unit-core subtree. Hence all buried leaves high and J_int=+/-1 mod2^23, contrary to Section4. This uses only the depth of the smallest leaf of such a pure root, not a bound on any other depths. Other mixed or nonunit cases remain.

## 6. Executed verification and limits

carry_audit.mjs actual two identical BigInt runs: 20224 distinct-odd exponent/depth carry controls,1603 nontrivial explicit merge certificates,720 branching unit-core profiles,180288 exact subset terms,499 separated valuations,101 deep-minimum cases outside hypothesis,120 direct-3 valuations,250 high attachment congruences,5 genuine local prime-broom controls,4 small source-divisibility checks. Synthetic profiles may have composite labels/exponents; no H2 solutions claimed. Source commit 881902dfe1ec3dcb072b2863fc6a04021dbeac80 blob cdcd38719b9434e89d060a22a6d54d0497ada8e4, output commit cead43eb91a127a1c2b259a014e8bc7d25a19016 blob 9370e71322b442a600c1033ab333a110044246e0, exact readbacks.

frontier.py and projected.py each actually executed twice in Python3.13.5 / NumPy2.3.5 with byte-identical outputs. Primary 30 low optional primes,59 high retained labels,559 certified composite rejects,79535 low-subset search nodes,15576 real candidates across7 X, other44 no candidates; none has c_int=0. Independently projected maximum-val bound: same nodes and candidate counts in all51 rows, zero too-divisible candidates, relaxed witnesses at maximum for each of7 cases. The earlier star certificate counts happen to agree since (6) is the same necessary interval, not newly counted as exclusions of all H2. New result is its arbitrary-depth extension and residue-distance/precision bound, not replay alone. Source readbacks exact local Git hashes: frontier.py f16d1ec8ad64bdd0888f3481018e0a614d57deed commit79298d25151d9badf25f9bf64bf6d8f9faf537d8, projected.py 051b2486dc6530fa13f80348f72a3ff53f5a07ea commita450c0c0842a35f368b76d4d0bd8e2a5155261b1. Full outputs generated locally, summary transcribed and saved as verification_summary.json commit b882d84391cf85356ba965e484a344ec2641cf4f blob092d56a8348b23010163304dcebe2a7346c4cb23. Reproduce in this directory:
node carry_audit.mjs > carry-repeat.json
cmp carry-repeat.json carry_verification.json
python frontier.py > frontier.json
python projected.py > projected.json
sha256sum frontier.py frontier.json projected.py projected.json
Compare hashes to verification_summary.json. Full Python outputs are reproducible, not claimed individually uploaded. Local lean and lake commands returned no path; no new Lean module or kernel/axiom acceptance. No official checker/submission, assignment, lease or old-repository writes.

O. Original H2/#1052 OPEN. The new unrestricted-size and arbitrary-depth frontier is conditional on small total transfer, high dyadic a and e=4 mod8. The alternative of a buried small leaf or nontrivial nonleaf-child residue is not ruled out. General nonunit trees, arbitrary X, and other parity branches remain. No absolute uniform bound on a,e,X and no progress percentage claim.
