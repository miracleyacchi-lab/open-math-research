# Net supply, exact minimum cuts, and recurrent supplier alternatives

2026-12-11 JST — M/C/O: mathematical deductions and exact finite regressions, not a solution of an official open node. Research baseline `84524a4fa980ddd146d39fd6fd157ba9e74124ed`; prepublication head `5bc37759e7dcf22bad37039f3d19f7edfeb2b88a`; ledger `e30eeac98b92ea37921ec66565d8e61ed5ac765b`. Read current workflow `c8eec8f1bd98c0589df86fc8a17728f7ad53be0e`, verification `fee1ace03945d460fdcefe86e70a28de4395f539`, guard `f804502402a6d60538e655d44072a3077f239f81`, and prior reports listed below. The attempted atomic GitHub publication returned `UNKNOWN: Action failed` after the storage-equivalent check; no confirmed new commit or branch update. This independent local manuscript and reproducer preserve the mathematical results. The original shared ledger and earlier commits are not modified.

Exact target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`, its `.R2.H1` and `.R2.H2`, sibling `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H1`, and root `Erdos1052.erdos_1052`. Earlier parent and R2 blobs `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8` and `f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`, merged PR169273, are inherited provenance, not freshly retrieved. Both parities of e and all literal conditions are preserved by proving results on the broader exact balance. Original problem and Formal Conjectures checked open. No complete archive, competition, official-tree, or lease audit.

Prior reports relative to `Erdos1052/Reports/`: `valuation-lattice-20261210/PROOF.md` (finite valuation matrix and independence); `split-dyadic-frontier-20261210/PROOF.md`; `split-supply-20261210/PROOF.md`; `reservoir-distortion-joint-capacity-20261211/PROOF.md` blob a1f4178dc545f13b8ae1fb29d1cf888107515a02; `joint-cost-unary-budget-20261211/PROOF.md` blob bad598f371a5f9f56b9d48b7f63e8698a885e965; `two-bad-arms-split-compactness-20261210/PROOF.md`; `auxiliary-prime-local-charge-20261205/PROOF.md`; `leaf-budget-root-mass-20261204/PROOF.md`. Targeted ledger comparison. Credit earlier rational-prefix gap, fixed-count finiteness, and finite valuation-graph reachability. New synthesis: arbitrary cut-wise explicit component bounds, exact compression of minimum cuts, simultaneous flow necessary conditions for positive escaped mass, and a recurring supplier trichotomy. No worldwide priority claim.

## 1. Universal cut bound

For an actual unitary perfect number, write the canonical components as x_p=p^e_p with distinct prime bases p. The exact identity is prod_p(x_p+1)=2 prod_p x_p. The binary component is 2^a with a>=1. For a nonempty finite subset U of odd bases, define

    d_p(U)=e_p-sum_{q in U}v_p(x_q+1)=sum_{q outside U}v_p(x_q+1),
    D(U)=prod_{p in U}p^d_p(U),
    H(U)=sum_{p in U}v2(x_p+1), m=|U|.

The exact reduced fraction F(U)=prod_{p in U}(1+1/x_p)=N/D has denominator exactly D(U): all its negative valuations are deficits on the bases in U, by the full valuation identity. The numerator is divisible by 2^H. Since 1<F(U)<2 (the binary component is omitted), D is odd and D>=3. Consequently

    2^m <= 2^H <= N < 2D,
    m <= H < 1+log2 D.                                    (1)

**Theorem A.** Every component in U is less than D^(3D), and their product is less than D^(6D). More precisely order x_1<=...<=x_m, put R_j=prod_{i<=j}x_i, R_0=1 and F_j=prod_{i<=j}(1+1/x_i). Then

    x_j < 2(m-j+1)D R_(j-1),
    R_j <= (2mD)^(2^j-1),
    x_m < 2D(2mD)^(2^(m-1)-1).                            (2)

Proof: the positive rational gap F(U)-F_(j-1) is at least 1/(D R_(j-1)). On the other hand 1-prod_{i>=j}(1+1/x_i)^-1 <= sum_{i>=j}1/x_i, so this gap is <2(m-j+1)/x_j. Combine, iterate R_j<2mD R_(j-1)^2, and specialize j=m. Since 2m<=2(1+log2 D)<=D² for D>=3 and 2^(m-1)<D, x_m<2D(D³)^(D-1)<D^(3D), R_m<(D³)^(2D-1)<D^(6D). The log inequality follows at D=3 and by increasing derivative difference thereafter. The rational-product theorem itself holds for arbitrary odd integer labels (including repeated labels) with F<2; interpretation of D as actual incoming supply uses the UPN equation. This does not bound D(U) universally.

## 2. Net supply and block compression

Retain as hubs binary2 and every split odd base (a base supplied by at least two distinct component numerators). Any additional odd bases may be retained. Each nonhub receives its entire supply from a unique parent. Follow this supplier until a hub is reached; when the parent is odd, x_parent>=2*x_child-1 and increases strictly. A binary parent terminates the chain; it need not be larger than its child (e.g. 2 supplies3). The block B_p consists of hub p and its nonhub descendants without crossing another hub. Blocks partition all components. For odd hub q set W_(q,p)=sum_{r in B_p}v_q(x_r+1), including self-transfer. Then for odd p,

    d_p=e_p-W_(p,p)>=1,
    F(B_p)=2^H(B_p) prod_{q odd hub,q!=p}q^W_(q,p) / p^d_p.

Thus D(B_p)=p^d_p. By Theorem A,

    e_p < 3 d_p p^d_p <= 4 d_p p^d_p.                      (3)

The sharper bound from (2) is e_p<2^(|B_p|-1)[d_p+log_p(2|B_p|)], since p^e_p is the largest component in its odd block. Bounded net external supply gives a polynomial exponent envelope even when p, other hubs and internal self-supply vary. No uniform bound on d_p established. For ANY nonempty odd hub subset J, the union U_J of its blocks has

    D_J=prod_{q in J}q^(sum_{p hub outside J} W_(q,p)).      (4)

All internal circulation, including between distinct hubs, is canceled. Theorem A bounds every component and the entire product of U_J by this external cut denominator.

### Exact logarithmic flow compression

In the full directed graph on prime bases use edges p->q to odd q, capacity v_q(x_p+1)log2 q. Omit edges into binary2. The compressed graph on hubs has capacities W_(q,p)log2 q (self-loops may be dropped). Full cut into U has capacity log2 D(U), compressed cut into J has capacity log2 D_J.

**Theorem B.** For every prescribed odd hub membership J, the minimum full cut capacity among all full cuts with exactly this hub membership equals log2 D_J. Therefore full and compressed minimum cuts agree for any hub target or for prescribed simultaneous demands on hub targets.

Proof: union of blocks gives equality as one full cut. For the converse, route every compressed contribution v_q(x_r+1)log2 q from its initial hub along the unique nonhub path to r, then edge to odd hub q. The total routed mass through a nonhub incoming edge into x is the odd-hub output from its entire intrinsic nonhub subtree T_x. Exact cancellation gives

    F(T_x)=2^H(T_x) prod_{q odd hub}q^W_(q,T_x)/x.

Since H>=1 and F(T_x)<2, the total routed logarithmic output is <log2 x, the full capacity on its incoming edge. Final edges to hubs use their exact capacities. Each route from outside hub J to inside hub J crosses any full cut with these hub memberships at least once. Summing demands proves full cut >=compressed cut. Routes to the same initial hub may be ignored in cut evaluation. This proves the exact equality.

The canonical full edge-capacity assignment has positive absorption v2(x_p+1)-log2(1+1/x_p) at every odd vertex. At an odd block, absorption is H(B_p)-log2 F(B_p)>0. The full binary source output is log2(2^a+1), equal to total odd absorption. The compressed binary source output is only the deliveries to odd hubs, not all full output. This distinction matters. We do not assert that all edge capacities can be redirected simultaneously to a single arbitrary target.

Define b(q)=min_{J containing q, excluding2}log2 D_J, D_*(q)=2^b(q), an odd integer. By max-flow/min-cut, b(q) is exact maximum flow from2 to hub q. The finite real-capacity theorem follows by compactness of feasible flows and residual-path augmentation at a maximum; no residual source-sink path implies a saturated reachable-set cut. For simultaneous demands, add a supersink with each demand as a terminal arc capacity; feasibility is equivalent to every incoming cut being at least the sum of demands on terminals on its inside. Theorem A gives

    e_q log2 q < 3 b(q) 2^b(q).                            (5)

For any nonempty J, the sum of log2 component labels in U_J is less than 6(log2 D_J)D_J. Thus large components cannot hide inside cyclic blocks behind uniformly bounded incoming cuts. The own-block cut gives b(q)<=d_q log2 q; minimizing over larger unions can improve (3).

## 3. Positive escaped mass requires large simultaneous throughputs

Inherit prior first-power far-scale and joint-capacity theorems: `reservoir-distortion-joint-capacity-20261211/PROOF.md` C/D and `joint-cost-unary-budget-20261211/PROOF.md` A. Let S be split bases; prime leaf s is an exponent-one unsplit component with no unsplit child. For nonempty I subset S let Q_I=prod_{q in I}q. N_I[d0] counts prime leaves where each q in I occurs exactly once in s+1 and s+1>=Q_I^d0, for integer d0>=1. In particular N_I<=min e_q. In a divergent UPN sequence extract a->infinity and diagonalize odd component membership. Recurring C*, delta=ln(2/F(C*))>=0. Earlier theorem: if delta>0, for any fixed M,d0>=1, B>=2, A>0, eta>=0, liminf reciprocal mass >=delta/2 of prime leaves containing a qualifying M-tuple I with every q>B and N_I>A Q_I^eta. Also the weight sum prod_{q in I}1/(q-1) over such tuples diverges. This is the earlier clique theorem at order j=M and joint-cost divergence theorem. Their weighted sieve and tail dependencies were read, not fully rerun.

**Theorem C1.** For every fixed K>=1, positive delta implies

    sum_{q in S,b(q)>K log2 q}1/(q-1) -> infinity.

Indeed if b(q)<=K log2 q, (5) gives e_q<3K q^K. A uniformly bounded harmonic sum on the complementary high-relative-flow set implies uniform reciprocal tightness by the prior first-power hybrid criterion (k=ceil(K)+2, N_q<=e_q). A bounded subsequence contradicts delta>0. Thus even very large self-supply or internal cluster circulation cannot substitute for large external MINIMUM cut. This also provides a sufficient uniform-tightness condition using high-flow harmonic weight. No uniform flow bound shown for all solutions.

**Theorem C2.** For every fixed M,d0>=1, B>=2, lambda>=1, delta>0 implies liminf>=delta/2 of the reciprocal mass of prime leaves containing a qualifying M-tuple I of split q>B for which the network can simultaneously deliver lambda log2 Q_I to EACH q in I from binary2. The harmonic tuple weight sum over such flow-admissible tuples diverges.

Proof: choose eta=lambda*M+1, A=3 lambda M in the earlier heavy-tuple theorem. If N_I>A Q_I^eta then e_q>A Q_I^eta for each q in I. If b(q)<=lambda M log2 Q_I, (5) gives e_q<3 lambda M Q_I^(lambda M)log_q Q_I <=3 lambda M Q_I^(lambda M+1), a contradiction. Thus each target mincut exceeds lambda M log2 Q_I. Every cut containing at least one target has capacity greater than the entire demand of M terminals, so simultaneous flow is feasible by supersink construction. This is stronger than merely having separate flows to each member. Different tuples may use overlapping edges; no simultaneous common flow for all tuples asserted. The full binary output gives lambda M log2 Q_I<=log2(2^a+1). No contradiction yet to growing such networks.

## 4. Recurring limit: external versus stable suppliers

For p^e in recurring C*, define epsilon_p=e-sum_{x in C*}v_p(x+1)>=0. Sum is finite <=e by eventual coexistence of every finite subset and actual valuation equation; at most e recurring suppliers. For finite U subset C*, write

    D_ext(U)=prod_{p^e in U}p^epsilon_p,
    D_rec(U)=prod_{p^e in U}p^(sum_{x in C* outside U}v_p(x+1)).

Then D(U)=D_ext(U)D_rec(U). D_ext(U) is exactly supply into these fixed targets from nonrecurring components (including binary) in every sufficiently late host, since all finitely many recurring suppliers of those targets eventually coexist. No assumption all of C* ever coexists. Equations (1),(2) imply

    log2 D_ext(U)+log2 D_rec(U)>H(U)-1,
    max label in U <[D_ext D_rec]^(3 D_ext D_rec).

If C* infinite and total permanent deficit sum epsilon_p log2 p finite, every exhaustion by finite U has log2 D_rec(U)->infinity, at least |U|-1 minus the fixed total. If permanent deficit infinite, arbitrarily large fixed finite sets require arbitrarily large influx from escaping components. With delta=0,C* must be infinite (finite F=2 could not coexist with positive binary factor). This is a supply-transport alternative, not a contradiction: reciprocal mass and logarithmic flow capacity are different.

## 5. Assigned H2: exact mincut geometry and recurrent supplier trichotomy

Exact E=(2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod P, with ordinary P distinct odd primes excluding5. Retain2,5 as hubs, ordinary forests D2,D5. X=v5(2^a+1)+sum_D2 v5(p+1). Compressed mincut for5 is EXACTLY X log2 5; (2) recovers e<3X5^X, NOT a sharper fixed-X bound. Prior stronger bound retained. For ordinary p in D2, exact full mincut b(p)=log2 p, by its unique incoming edge and ancestor path capacities >=log2 p. For p in D5, exact b(p)=min(log2 p,X log2 5): upper via singleton incoming cut or whole five block cut; lower via routing from2 to5 in binary block plus direct edge and then 5->p path in five block, with ancestor capacities >=log2 p. Applies also if5 is an unsplit retained hub. This is exact network geometry, no upper bound on a.

For ANY a-divergent exact E sequence, thin to fixed e or e->infinity, diagonalize ordinary prime membership and supplier type (2,5,ordinary), source colors if needed. Ordinary limit P_inf infinite, with rational abundance T=2/(1+5^-e) at fixed e or 2 otherwise. Uniform smooth-leaf tails use fixed alphabet {2,5}: geometric Rankin sum sum_{h>=1,w>=0}(2^h5^w)^(-1/2)<infinity, and disjoint leaf-started paths with y-1>=2(x-1). First discard high leaf paths of uniformly tiny total reciprocal mass; finitely many low leaf paths have uniformly small tails above a sufficiently large component cutoff. Therefore F(P_inf)=T. A finite limit equals T and eventually coexists with binary factor>1 (and the actual five factor in fixed-e case), contradicting exact E. Intrinsic descendants of recurring ordinary vertices are fixed and present. Each vertex has <=1 ordinary parent, strictly larger. Every component with a root (no recurring ordinary supplier) is finite by downward decrease and finite factorization. Rootless component contains an infinite ancestor path.

**Theorem E.** Every such limit satisfies at least one of:
(i) infinitely many recurring branching vertices (>=2 ordinary children);
(ii) infinitely many recurring roots without recurring ordinary supplier, hence infinitely many distinct finite rooted components;
(iii) at least two infinite rootless connected components.

Proof: if (i),(ii) fail and there is at most one infinite component, P_inf is a finite union of finite rooted components plus at most one infinite component. The infinite component differs from a single upward infinite path by finitely many vertices: all off-path descendants attach at one of finitely many branching points, each with a finite downward subtree. Thus P_inf is finite or its abundance is finite rational times one infinite prime-path abundance, irrational by prior `two-arm-bands-20261209` and `two-bad-arms-split-compactness-20261210`. Contradicts rational T. If (iii) holds and (i) fails, both tails eventually unary and each has infinitely many nonunit edges, since m=2 forever gives return to0 modulo a starting prime. Prior four-height CRT theorem could strengthen to outside-allowed rows but is not required here.

At bounded X, e bounded by (3) or stronger prior result. Prior `auxiliary-prime-local-charge-20261205/PROOF.md` §1 gives tau(a_odd)<=C_epsilon(log(K_2+2))^(2+epsilon), K_2<=X, for all exact E (explicit packet/Matveev proof not rerun). Therefore only finitely many recurring ordinary primes can be persistently true source roots. Five source fixed e, finite. A fixed binary true root p requires ord_p(2)=2^(v2(a)+1)d, d|a_odd. If v2(a) escapes none; if stabilized each such p belongs to a fixed d. Infinitely many such d would force arbitrarily many simultaneous divisors of a_odd, contradicting bounded tau; each fixed d has finite prime factors of a fixed cyclotomic value. Thus in (ii) at bounded X, all but finitely many limit roots have actual ordinary parent tending to infinity on the SAME subsequence (supplier type stabilized, no recurring ordinary supplier). Total ordinary five-charge bounded by e, hence infinitely many of these disjoint finite rooted components wholly pure (no five charge at any vertex). For each J and B choose J fixed distinct pure roots>B, whose actual ordinary suppliers all tend to infinity. Parents may coincide; this is distinct supply edges, NOT distinct suppliers. It forces unbounded number of such moving suppliers per late host or unbounded degrees at moving suppliers. In (i) infinitely many recurring branch vertices have OWN charge zero, not necessarily wholly pure subtree; in (iii) with (i) false, both tails eventually pure unary with unbounded nonunit events. This refines earlier local-leaf/two-arm alternative into stable branching versus migration of finite pure trees without global leaf bound. It is subsequential, not an effective uniform cutoff over all solutions. None of all three alternatives excluded generally. Both parities and sibling scope.

## 6. Validation and publication

Connector arithmetic regression: first version incorrectly required the parent size inequality for the binary parent; corrected to explicitly terminate at hub2. Two corrected executions identical: 5 known UPNs,25 valuation rows,2069 nonempty odd cuts,15339 ordered-prefix controls (including relaxed products),3069 max and3069 product bounds,24 block profiles,40 block identities,94 tree-route bounds,16540 compression cuts,60 exact single-sink flow checks,99 exact multisink checks,40 net bounds,17 single-five geometry checks,6207 finite recurring-deficit controls,1000 relaxed odd products,3 binary-root size exceptions. Flows represented by products of positive exact rationals rather than rounded logarithms. The connector publication failed; the separate independently implemented local Python reproducer and its actual deterministic log accompany this manuscript. Finite controls not proof by sampling or actual H2 witnesses. No Lean/Lake, kernel/axiom, official checker or submission, no new official node closure. Prior weighted sieve, packet divisor theorem and single-ray irrationality dependencies explicit, not fully independently rerun. Main remaining gaps: universal external mincut bound or exclusion of large simultaneous networks, exclusion of all full-mass trichotomy alternatives, rational product of multiple independent prime rays. No numerical completion percentage.

Sources: https://www.erdosproblems.com/1052 ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; https://github.com/lefttosolve2/open-math-agents/pull/169273 ; Subbarao–Warren, Canadian Mathematical Bulletin 9 (1966), 147–153, DOI 10.4153/CMB-1966-018-4; earlier repository reports listed above.
