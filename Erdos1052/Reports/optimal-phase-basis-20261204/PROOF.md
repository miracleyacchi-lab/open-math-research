# Erdős 1052 — exact phase-width optimization and cumulative integer-basis compression

2026-12-04 JST. M: mathematical derivation. C: executed exact finite regressions. P: Lean helper candidates pending exact CI. O: original H2 remains OPEN. This report gives a constructive approximation theorem, not a universal assertion of favorable structural cost.

## 1. Domain, provenance, and inherited estimate

Use the exact FiveSupport identity
(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P is a finite set of distinct ordinary primes other than 2,5 and a,e>=1. Ordinary valuations give unique incoming supply and disjoint complete descendant trees. Let D2,D5 denote the two source forests, h=v2(p+1),w=v5(p+1),c=v5(2^a+1)<=2 (inherited), X=c+sum_D2 w=e-sum_D5 w, Y=sum_D5 h=a-sum_D2 h. Then X>=1, 2^Y<5^X<2^(Y+1), and the ordinary abundance product F(P)<2.

Starting ledger 35f335d0f62c7654fecb96661d9e88e15fcc1768 (2042 lines), source pointer, VERIFICATION, active root imports, exact saved H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 checked. The preceding ledger had a CI-status correction, which is preserved. Original target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 unchanged, goal absolute uniform upper bound on a. Read previous path-residue-oscillation proof ec313d635af73cc74fad9b5c949019fb9e21c535, circular-packet proof 0b61f9f197c2c041de66246a5fd3937a2669a80c, PATH_PLATEAUS.md ab66c9229bf1c9bb258f9c2d812a2ed1119ae129 and relevant root-local, distinct-level, all-denominator, fractional Laurent and recurrence records. This is targeted continuity review, not exhaustive line-by-line reproof of every archival file. Public https://www.erdosproblems.com/1052 and https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean checked open. No new external analytic theorem or literature priority claim.

Take a genuine complete ordinary-prime tree rooted at p|beta^n+1, beta in {2,5}, gamma=7-beta, n>=1. Write p_v+1=beta^b_v gamma^t_v prod_child p_c, b_v,t_v>=0, H=sum b,T=sum t. Exact cancellation p F(tree)=beta^H gamma^T. For any q>=1 and j_v>=0 integers, let I be the number of ancestor-closed ideals including empty, E(A)=sum_(v in A)(q b_v-n j_v), Delta=max_A E(A)-min_A E(A). Inherit from the previous path-residue proof (including selected-zero fallback for binary roots):
  log_beta p <= Delta+q B_i,
  B_i=T log_beta gamma+log_beta I+4*1_(beta=2).                 (O)
This is valid for every actual tree and every q,j, even when a binary resultant vanishes. We do not re-count the previous proof as new or claim all determinants are nonzero.

## 2. Exact global rounding optimization for a tree

This section is combinatorial: any finite rooted tree, nonnegative integer weights b_v and positive integers n,q are allowed; primality is unnecessary. Write H_v=sum b over the entire subtree of v and J_v=sum j over the subtree. Let r_v=q H_v-n J_v. Complements of ancestor-closed ideals are precisely unions of disjoint complete subtrees based at an antichain (empty antichain permitted). Consequently
  E(A)=r_root-sum_(v in boundary(A)) r_v.
Thus
**Delta=max_antichain sum r_v - min_antichain sum r_v.**         (1)
This also proves every singleton r_v and zero lie in the antichain-sum range.

Conversely choose any integers r_v congruent to q H_v mod n, and set
  j_v=(q b_v+sum_child r_c-r_v)/n.
These are integers and define valid rounding precisely when all are nonnegative. Telescoping recovers r_v=q H_v-n J_v. For a fixed choice r, the extrema of antichain sums, including empty, are P_v and -N_v, where
  P_v=max(r_v,sum_child P_c),
  N_v=max(-r_v,sum_child N_c).
In particular Delta=P_root+N_root.

### 2.1 Exact short-width test using at most number_of_vertices+1 cuts

Define residues s_v=(q H_v mod n) in [0,n). Suppose some rounding has Delta<n. All singleton r_v and zero lie in an interval of width <n. Let l=min(0,min_v r_v), so -n<l<=0. Then every r_v is in [l,l+n), and is the unique lift of s_v into that half-open interval. If l=0 all lifts are s_v. If l<0 then c=l+n is a positive residue attained by some vertex, and
  r_v=s_v-n if s_v>=c, r_v=s_v otherwise.
Therefore every possible rounding of width <n is represented by a cut from {0} union {s_v}. For each cut calculate the lifts, reject if some j_v<0, and compute exact width by (1). The cut0 is feasible (subtree floor rounding). If the minimum cut width <n, it is the GLOBAL minimum over all nonnegative integer assignments. Otherwise no assignment has width <n. There are at most Nvertices+1 cuts, each needs O(Nvertices) arithmetic operations. This is a complete short-width test, not merely a heuristic search over some roundings.

### 2.2 Exact optimization at arbitrary widths; finite range derived, not assumed

Let D0 be the width of the feasible floor assignment r_v=s_v. Every optimal assignment has width <=D0 and hence every singleton r_v in [-D0,D0]. Also r_v<=q H_v. Thus restrict each vertex to the finite set
  R_v={r in Z : -D0<=r<=min(D0,q H_v), r congruent q H_v mod n}.
There is no guessed cutoff. Run dynamic programming bottom-up with states (r_v,P_v,N_v). For each r_v in R_v and combination of child states accept precisely if q b_v+sum r_c-r_v>=0; compute P_v,N_v as above. Discard states with P_v+N_v>D0. For a fixed r_v retain only Pareto-minimal (P_v,N_v) pairs. Pruning is sound because parent feasibility depends on child r values only and both extrema are nondecreasing functions of child extrema. Every globally optimal assignment survives or is dominated by another no worse one. The minimum root P+N is exactly min_j Delta for all n,q. All states finite; no polynomial-time guarantee for arbitrary widths or large numerical data is claimed. For a genuine prime tree, (O) can now be applied to the computed optimal width rather than an arbitrary path partition. This does not imply the optimum is uniformly small.

## 3. Cumulative integer-basis representation gives an actual denominator

Take a nonempty disjoint collection of genuine complete trees at the SAME source beta^n+1, with F(collection)<2. Let L=log_beta(prod roots), H=sum own charges, T=sum cross charges and B=sum_i B_i from (O). Write c_beta=log_beta 2. Exact cancellation implies H<L+c_beta. Also B>=c_beta because the collection is nonempty and each tree has at least two ideals.

Choose any partition of each tree into downward vertex-disjoint paths (select one child at each nonleaf). Along a path P list prefix charges S_j=sum of own b over its first j vertices, including S0=0. The sequence is nondecreasing. Independently in each ROOT tree i, choose a finite list of positive integer anchors z_(i,1),...,z_(i,k_i) (not required linearly independent or distinct; call this a basis in the sense of an integer generating list). For every path prefix give a representation
  S_j=sum_(ell=1)^k_i c_(P,j,ell) z_(i,ell)+r_(P,j),
with arbitrary SIGNED integer coefficients and signed integer residual, taking all zero at S0. There is always a representation with some cost (e.g. empty anchor list and residual S_j); small cost is not automatic. Set
  C_P=max_j sum_ell |c_(P,j,ell)|,
  R_P=max_j |r_(P,j)|,
  C=sum_paths C_P, R=sum_paths R_P, k=max_i k_i.
The same anchors may be used across arbitrarily many paths in a tree. Counts C,R do not sum errors per vertex; they use the maximum over prefixes on each path, then sum over paths. They are actual computed costs.

For any integer Q>=2, Dirichlet's pigeonhole argument on k_i coordinates z_(i,ell)/n gives independently in each root tree
  1<=q_i<=Q^k_i, integers u_ell, |q_i z_(i,ell)/n-u_ell|<1/Q.
For k_i=0 use q_i=1. For each prefix,
  |q_i S_j-n sum c_(P,j,ell) u_ell| <= n C_P/Q+q_i R_P.
Consequently the residues q_i S_j mod n lie in a circular arc of length at most min(n,2n C_P/Q+2q_i R_P). Using the preceding path-residue lifting method, choose all their lifts in a shortest arc of length strictly less than n, then translate the lift of 0 to zero. The resulting integer assignments along each path are nonnegative: adjacent prefix difference q_i b is nonnegative, while lift difference is <n, so the integer quotient difference is greater than -1. Every ancestor-closed ideal meets each downward path in a prefix, hence its width is at most the sum of these arc lengths. In particular the actual constructed rounding has
  Delta_i <= (2n/Q) sum_(paths of i) C_P +2q_i sum_(paths of i) R_P.
Apply (O), let M=Q^k, and sum:
**L <= M(B+2R)+2n C/Q.**                                      (2)
No special gcd/nonvanishing conditions, no limit on path length, no bound on the number of distinct individual heights, no need to round coefficients of a basis representation independently at individual vertices. All q_i constructed from actual chosen bases.

If L>=n/(2t) with positive integer t, choose Q=8t max(1,C). Equation (2) gives
**n <= 4t (8t max(1,C))^k (B+2R).**                           (3)
For fixed k with actual C<=C0 n^delta and B+2R<=A n^theta, C0,A>=1, delta,theta>=0, k delta+theta<1, this yields the explicit absolute cap on that regime
  n <= [4t (8t C0)^k A]^(1/(1-theta-k delta)).
This improves the applicable structural classes over separate approximations of individual heights when their differences vary arbitrarily but cumulative errors cancel. It is not a proof such cost estimates hold for every exact H2 solution.

## 4. Anchor one actual large scale per root: pay only secondary coefficients

Assume each considered root tree has k_i>=1 and designate one anchor m_i=z_(i,1), 1<=m_i<=n. Put m_*=min_i m_i. Define the SECONDARY coefficient cost
  C_perp,P=max_j sum_(ell>=2)|c_(P,j,ell)|, C_perp=sum_paths C_perp,P.
The multiplicity of the first anchor does not appear in C_perp. Keep R,B,k as in Section 3.

For each tree approximate only the k_i-1 secondary coordinates z_ell/m_i by pigeonhole: there are 1<=q0_i<=Q^(k_i-1) and integers u_ell with |q0_i z_ell/m_i-u_ell|<1/Q, and take u_1=q0_i exactly. Choose q_i nearest n q0_i/m_i. Then q_i>=1, |q_i-n q0_i/m_i|<=1/2 and q_i<=3n q0_i/(2m_i). For a prefix the identity is
 q_i S_j-n sum c_(P,j,ell)u_ell
 = (q_i-n q0_i/m_i) S_j
   +(n q0_i/m_i) r_(P,j)
   +n sum_(ell>=2)c_(P,j,ell)(q0_i z_ell/m_i-u_ell).
The first term has oscillation <=H_path/2, not H_path, since S_j increases from0 to H_path. The other two terms have oscillations <=2n q0_i R_P/m_i and <=2n C_perp,P/Q. Take shortest circular arcs of these actual prefix residues and lift exactly as above. Thus
  Delta_i <= H_i/2+2n q0_i R_i/m_i+2n C_perp,i/Q.
Sum (O), use H<L+c_beta, and put M=Q^(k-1). We obtain
  L <= 2 sum_i q_i B_i+c_beta+4n sum_i q0_i R_i/m_i+4n C_perp/Q
    <= (n M/m_*)(3B+4R)+c_beta+4n C_perp/Q
    <= 4n M(B+R)/m_*+4n C_perp/Q.                             (4)
The last step uses c_beta<=B and nM/m_*>=1. Only the secondary coefficients, not repeated first-anchor counts, enter the approximation term.

For L>=n/(2t), choose Q=16t max(1,C_perp). Therefore
**m_* <= 16t (16t max(1,C_perp))^(k-1) (B+R).**              (5)
If C_perp=0, drop unused coordinates and use q0_i=1, zero approximation term; obtain m_*<=8t(B+R). This is not a new assertion of a bounded scale for all H2; it is a necessary inequality for every representation of any mass-carrying collection. Independent anchors across roots, many variable paths, arbitrary branching, arbitrary repeated or nonrepeated words allowed.

For fixed k,t, suppose actual costs m_*>=n^sigma, C_perp<=C0 n^delta, B+R<=A n^theta, constants A,C0>=1, exponents 0<sigma<=1, delta,theta>=0. If sigma>theta+(k-1)delta, then the explicit cap is
**n <= [16t (16t C0)^(k-1) A]^(1/(sigma-theta-(k-1)delta)).** (6)
This is distinct from approximating individual levels and from choosing a common integer lattice in the previous theorem: an independent rational denominator per root is actually constructed by approximating several possibly incommensurate anchors; only cumulative residuals are paid. For example a path whose prefix S_j is a varying integer combination of two large step sizes plus a bounded drift is permitted even if its individual own-height alphabet and repeated-motif syntax grow. These are statements about the arithmetic representation of the actual forest, not assumptions of existence of primes with prescribed profiles.

## 5. Joint source application, and an explicit obstruction to the height-only strategy

For actual full D2 with a>=10, ordinary root mass >a-5>=a/2 by inherited c<=2. For D5 root mass >e-log_5 2>=e/2. Use t=1 in (3) and (5). The actual costs are
  B2=(X-c) log2 5+sum_i log2 I_i+4r2,
  B5=Y log_5 2+sum_i log_5 I_i<2X
as in previous proof, because each D5 ordinary vertex consumes >=1 dyadic unit. With independently chosen cumulative bases on the two sides we get
  a<=max(10,4(8 max(1,C2))^k2(B2+2R2)),
  e<=4(8 max(1,C5))^k5(B5+2R5),
and the anchored (5) holds for each side and mass-carrying subcollection as applicable. These use the SAME actual X. Neither gives a uniform bound on X or ensures one of the two sources has a sufficiently inexpensive basis. Empty D2 means a=2 by the inherited direct cap.

There is a simple obstruction to deriving a universally favorable scale merely from tree shape, own-charge budget, and ideal count. For integer n>=10 take an ABSTRACT unary path with n-5 entries 1 followed by one 3, H=n-2, and all cross charges zero. Prefix set S={0,1,...,n-5,n-2} omits exactly 3 integers from [0,n). For any q>=1, let g=gcd(q,n). The complete set of q times residues in [0,n) is a grid of spacing g. Removing three inputs can remove at most three grid residues. The largest cyclic gap of the remaining set is at most 4g (trivial if n<=4g). Therefore shortest-arc width C>=n-4g>=n-4q. A unary tree's optimal Delta equals its shortest-arc width (the lower bound follows from the residues of all ideal-prefix weights, the upper bound from the path lifting construction). Hence
  min_j Delta+q(4+log2 I)>=n+q log2 I
for every q. For large n even omitting the 4, log2 I>=4 suffices. The model has one leaf and B=O(log n), but no choice of q gives a useful norm contradiction to logarithmic root mass below n.

This obstruction is robust to adding any fixed finite prefix deficit D=n-H>=2 in the path, replacing H=n-D, so at most D+1 residues omitted and the bound is Delta>=n-(D+2)q. For fixed D, growing log I again absorbs that loss. In particular a fixed numerical transfer budget and a fixed number of extra small trees do not by themselves cure the phenomenon. This is NOT a counterexample to H2 or the exact norm theorem: the displayed all-1 path above leaf7 yields labels 7,13,25,... and therefore fails genuine primality (and source divisibility is not asserted). It establishes only that this arithmetic height/entropy constraint cannot prove finiteness without additional prime/source information. The earlier PATH_PLATEAUS and recurrent-path results constrain actual prime chains; this report does not reprove them. Further work must connect prime arithmetic to the cumulative basis costs or find a separate obstruction, rather than simply assume a favorable basis.

## 6. Exact verification, formalization, and limitations

Primary audit.mjs commit df97c6a73815e6cf6d559f3ef0850e852e9e9eda, readback blob 2842ed867eda8d262ef7df58cbca221ccdaa4c80; verification.json commit a8962c96bd1e4686a4fad30fdb2fe09910d2a36b blob 5216b2166a3ab4ac1da1a21f5026eb2da9f34d28. Two actual runs in JavaScript runtime byte-identical. 600 synthetic trees, 83785 brute residue assignments (small sizes only), 7775 retained DP states, 776 exact optima (660 below n,116 >=n), 2851 cut trials/2554 feasible, 2554 antichain identities,1288 Dirichlet approximation checks,644 anchor checks,560 signed coefficient profiles counted at prefixes,2520 path lifts,44 actual local prime trees,220 local norm checks,28875 dense controls,9994 aggregate implications.

Independent independent.mjs commit bf573118e596b41102cb1507d429c56afa7e76f3 blob 2552d06302e8409dd42bd8aaf1c4ddbdfa6e7e6d; independent.json commit 87b5259a05a6ca1e2da4b11e71bb4e4bae0fa2d1 blob 8dc0e9b0bb773057969e0515e73761173e35fa33. Two actual runs byte-identical. Direct enumeration of row assignments using derived J bound and independently listing all ideals:179 completed small trees (41 sampled cases skipped when derived Jmax>12; not an exhaustive range claim),60779 direct assignments,782066 individual ideal evaluations,159 short-cut equality and20 >=n controls. 550 long variable prefix profiles with signed secondary coefficients,550 exact secondary width inequalities,30185 nonnegative increments,190 one-anchor cases,12000 abstract aggregate controls. All four files saved and fetched again. Finite regressions, not proof of general theorem, not actual new H2 solutions.

Reproduce from directory:
node audit.mjs > /tmp/phase-basis.json
cmp verification.json /tmp/phase-basis.json
node independent.mjs > /tmp/phase-basis-independent.json
cmp independent.json /tmp/phase-basis-independent.json

Local command -v lean/lake returned no path. Three arithmetic-only Lean helper candidates at ResearchVerification/Erdos1052/PhaseBasisArithmetic.lean, commit 244153792e8f94d644808544a4462e337597948e, readback blob 240b0d37aa36cb6359467deb8333ebad32b9c714. Active import commit db305e1f990cfe901d71c048fc266e16e54db652, readback root blob deb3ef74cadf8f655f945de187031c81a69b05b0. Exact CI run 47316042987 observed in_progress at check; no new kernel acceptance or full audit claimed. No complete formalization of forest theorem/optimization algorithm. No official checker/submission, assignment/lease change or old-repository operations.

O. Original H2/#1052 remains OPEN. No absolute bound on a,e,X, rank k, secondary coefficients, or residual cost. The new exact optimization and constructive independent multi-anchor approximation are useful for actual structural reductions; the dense model explains the limitation of pursuing height-only improvements. No progress percentage increase asserted.
