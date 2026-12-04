# Erdős 1052 — cumulative path-charge cuts and active-width polynomial norm

2026-12-04 JST. M: elementary paper proof. C: executed exact integer regression checks. O: original H2 OPEN.

## 1. Domain, provenance and limits

Use the exact FiveSupport identity
`(2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p`,
where P is a finite set of distinct ordinary primes other than 2,5 and a,e>=1. Original H2 unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2, [exact saved statement](../../Research/legacy/phase9/target_H2.txt), blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Every ordinary prime has a unique supplier, so the complete ordinary forests are disjoint. All ordinary vertex labels are primes >1 and decrease along edges. Let D5 be the complete five-source forest, with root product P0=(5^e+1)/2, h_v=v2(v+1)>=1, w_v=v5(v+1)>=0. Then v=2^h_v 5^w_v prod(children)-1.

Set H=sum_D5 h, W=sum_D5 w, X=e-W. Exact cancellation and the other source's normalized factor >1 give 2^(H+1)5^W=(5^e+1) F(D5)<2*5^e, where F(A)=prod_(p in A)(1+1/p). Hence 2^H<5^X and X>=1. In particular H<=floor(X log2 5) and K=#positive w vertices<=H. No absolute upper bound on H,X,a,e, labels, depth or branching assumed.

Started from shared ledger blob 9eca8b478e5565f86fe2c0d20a69c1eea0ae7d13 (1841 lines). Read its full section inventory and selected earlier/current entries, exact H2, [signed-truncation-frontier](../signed-truncation-frontier-20261204/PROOF.md) (blob 01831429b1832bcff0fbd804354058c9438c5293), [WIDTH.md](../joint-budgets-20261204/WIDTH.md), prior all-packet ancestral cuts, local quotient charge, order-affine dispersion, signed half ancestor gap, primitive charge, successor-cyclotomic and near-quadratic records. Also compared retrieved conversation-only records. Not an exhaustive line-by-line reproof of all archived sources, nor a literature-wide novelty claim. Relevant literature: Subbarao–Warren 1966 doi:10.4153/CMB-1966-018-4; Graham 1989 doi:10.1080/00150517.1989.12429544; Maciejewski arXiv:2605.20475 (bounded box, not a proof of finiteness; no Higgs assumption used here). Public #1052 and Formal Conjectures still open. Previous signed cut norm and width/ideal-count mechanism are inherited. New steps: cumulative path divisibility, sign/parity saturation, comparability-sensitive charge recurrence, and active-width rather than all-row coefficient norm.

## 2. Cumulative path divisibility and exact signed lattice

For any antichain A of cut vertices (no strict ancestor pair), U is union of their complete subtrees INCLUDING the cuts, V is the complement, c=|A|. Write H_U,W_U,H_V,W_V for cost sums. Replace each cut label by -1 and evaluate the same recurrence at visible vertices; let R be the truncated product of ordinary root evaluations. All evaluated labels odd and nonzero.

For beta=2 or 5 define t_v^(beta)=sum of the respective valuation over the entire root-to-v path INCLUDING v. If all cuts have t_v^(beta)>=T, then
`R = P0 mod beta^T`.
Proof: replace cuts one at a time. The difference at cut v is v+1, divisible by beta^(own valuation). Propagating a difference to its parent multiplies it by the parent's multiplier 2^h 5^w and the product of the other current child values. Thus the difference in the root product is divisible by beta^(entire path valuation). All replacements are in distinct subtrees. Summing differences proves the claim, even with some own valuations zero. This is stronger than requiring each cut's own valuation >=T.

The inherited signed norm is |R|<=2^(H_V+c)5^W_V: multiplicative cancellation of all visible nonroot labels gives the multiplier product times correction factors |z|/(|z|+1) for positive z and |z|/(|z|-1) for negative z. Choose one negative child at each negative visible vertex. Negative paths end at distinct cuts; from cut magnitude 1 they grow at least by x->2x+1, so the product of corrections per path is <2 by telescoping. Discard the positive corrections. Also sign(z_visible)=product of signs of children, since subtracting 1 from a nonzero even integer does not change its sign. Consequently sign R=(-1)^c.

For beta=5, 1<=T<=e, 2R=1 mod 5^T, and R odd. Write 2R=1+j5^T. As 5^T=1 mod4, j=1 mod4. Thus |2R|>=5^T+1 when c even; |2R|>=3*5^T-1 when c odd. The exact total cost and norm give
`|2R| 2^(H_U-c)5^W_U < 2*5^e.`
Since H_U>=c, this proves **T+W_U<=e**. If c odd, or H_U>c, then **T+W_U<=e-1**: in the equality case of the first inequality the respective lower bound already exceeds or equals 2*5^e. In fact if T+W_U=e, necessarily c even, H_U=c, and 2R=5^T+1 (the only permissible positive j in the strict range). Every hidden vertex is a cut vertex and a leaf with h=1. Such a prime is 2*5^w-1; w>0 since label>1, and w even, since odd w gives a multiple of 3 greater than 3. Distinct primes imply distinct w. This saturation classification works with path-valuation cuts, with the parity of T unrestricted in that setting. At saturation c is nonzero (the empty cut has R=P0; it could satisfy T=e, W_U=0, H_U=c; exclude the empty-cut case in structural conclusions). For nonempty saturation T+W_U=e implies T<e.

## 3. Stronger ranks and grouped cap for own-valuation cuts

Specialize to nonempty cuts where every own w>=T. At saturation min_(v in A) w_v=T; otherwise apply section 2 to the SAME cut at T+1, contradiction. Thus T even, W_U even, e even. Therefore for odd e EVERY nonempty own-valuation cut satisfies T+W_U<=e-1.

Let w_1>=...>=w_K>0 and W_k=sum first k. First-high own-valuation cuts at T=w_k contain all vertices with w>=T. We get W_k+w_k<=e, strict (<=e-1) whenever e is odd OR k is odd. Indeed equality forces W_U=W_k and all hidden vertices to be distinct even-charged leaves; there must be exactly k such vertices, and c=k even. In equality case W_k>=k*w_k+k(k-1), because distinct even charges differ by at least 2. In particular **(k+1)w_k<=e-1 for ALL e,k**: if equality with e were possible, W_k=k*w_k, inconsistent with distinctness for even k>=2, and k odd already strict. Thus the earlier floor(e/(k+1)) becomes floor((e-1)/(k+1)). For odd e the strict prefix recurrence yields W_k<=(1-2^-k)(e-1).

For distinct positive own-charge levels u_1<...<u_l with multiplicities n_i and S_i=sum_(j<=i)n_j u_j, first-high cuts give for odd e u_i<=X-1+S_(i-1). Set Z_i=X-1+S_i. Then Z_i<=(1+n_i)Z_(i-1). Consequently **e<=1+(X-1) prod_i(1+n_i)** for all odd e; K=0 gives e=X. This improves the previous X prod_i(1+n_i) but is not a universal bound on X.

## 4. Growth only from earlier incomparable positive vertices

Use t_v=sum of w over root-to-v path. For any T>=1 choose first vertices where t>=T. Since t nondecreasing along paths, this antichain's hidden set is exactly {v:t_v>=T}; every first crossing has w>0. By section 2:
`T <= X + sum_(v:t_v<T) w_v`.
For each positive vertex i, put T=t_i (<=W<e). All positive strict ancestors have strictly smaller t. Subtract their charges from both sides. A positive descendant has strictly larger t, so
**w_i <= X + sum_(j:t_j<t_i, j incomparable to i) w_j.**
This is the new recurrence. It does not charge a vertex for the accumulated charges on its own ancestor path. If the first crossing frontier has odd size or a hidden extra dyadic unit, replace X by X-1. Saturation is possible only for terminal actual leaves h=1 with distinct even positive charges and even frontier size; no assertion of uniform strictness for path-charge cuts when e odd.

For any ancestor chain C of k positive vertices, write A_C=sum of its charges, R_C=W-A_C. Use a SINGLE cut at any v in C with T=t_v. Then t_v+W(subtree(v))<=e-1. The left side includes every charge of C and counts w_v twice. Hence **w_v<=X+R_C-1** for every v in C, and
**e<=X+R_C+k(X+R_C-1)**.
In particular, when all positive vertices lie on a single ancestor chain (K=k), **e<=X+(X-1)K<=X+(X-1)floor(X log2 5)**. No bound on pure vertices or chain length assumed. If X=1, nonempty single-chain case impossible. More generally R_C>=ceil((e+k)/(k+1))-X. This controls charge concentration on an arbitrary path.

For an exact combinatorial cap, order positive vertices by increasing t (arbitrary fixed order for ties). Put a directed edge j->i for earlier incomparable vertices. Define A_i=1+sum_(j->i)A_j, counting all nonempty directed paths ending at i, including singletons. The recurrence above and induction give w_i<=X A_i. Thus **e<=X(1+sum_i A_i)**, with no limitation on the graph.

For a chain of m positive vertices and r=K-m other vertices, a directed path cannot contain consecutive chain vertices. If it contains j of the r outside vertices it contains at most j+1 chain vertices. Each subset determines at most one path in the fixed total order. Consequently
**e<=X sum_(j=0)^r binom(r,j) sum_(l=0)^min(m,j+1) binom(m,l)**.
For r=1 the sharper count is 1+2m+1+floor(m^2/4), including the empty path: choose zero outside vertices (m singletons) or the one outside vertex with at most one chain vertex before and one after it, at most (1+m0)(1+m1) where m0+m1=m. Thus e<=X(2m+2+floor(m^2/4)). For fixed r the bound is polynomial of degree at most r+2 in X because m<=H< X log2 5. This does not supersede the prior fixed-width theorem in all cases (e.g. two long chains); it is an exact topology-dependent complement to it. The chain case is sharper than the old unspecified constant.

## 5. Sharpened width / ideal support cap by active paths

Compare prior WIDTH.md: e<=(3X+1)(1+K/L)^L in its more general marked model (collisions allowed). Here the exact unique-supplier forest permits a stronger bound, valid for arbitrary charged width L and all e parities. Let K>0; L is largest antichain of positive vertices. Form integral polynomials
`P_v(Y)=2^h_v Y^w_v prod_child P_q(Y)-1, G(Y)=2 prod_roots P_v(Y)-1`.
Then P_v(5)=v, G(5)=5^e, degree G=W with positive leading coefficient (inactive polynomials are actual constants >1); G's constant coefficient is odd, all other coefficients even. Every expanded monomial's selected positive vertices form an ancestor-closed ideal of the induced positive-vertex order. Thus the number M of nonzero exponent coefficients is at most the number I of such ideals including empty, with M>=2 for K>0. In that induced forest L equals the number of maximal positive vertices (each incomparable vertex has a distinct maximal descendant). A path partition into L chains of sizes k_j, sum k_j=K, gives I<=prod_j(1+k_j)<=(1+K/L)^L. This ideal-count part is inherited.

NEW norm: call a vertex active if its subtree includes a positive-charge vertex (including itself). Every inactive subtree has polynomial equal to its actual constant label; its root product is at most 2^(sum h) by cancellation, not a (3/2)-per-row polynomial norm penalty. The active forest has exactly L leaves, the maximal positive vertices. For an active vertex absorb all inactive child labels into its even multiplier c_v>=2. Define U_v=c_v prod_(active children) U_q+1 (majorizes coefficient l1 norm). Multiply by inactive root constants E_0. Multiplicative cancellation gives E_0 prod_active-roots U_v=E_0 prod_active c_v prod_active U_v/(U_v-1). The multiplier product E_0 prod c_v<=2^H, since inactive subtrees are disjoint, all w zero. Partition active vertices into paths by choosing one active child at each nonterminal; exactly L paths end at distinct active leaves. Each U along a path upward from virtual 1 grows at least by x->2x+1, so product U/(U-1) along each path is <2. Hence
**||G||_1 <= 2^(H+L+1)+1 <= 2^(L+1)5^X**,
where the final inequality follows from integer 2^H<5^X. Also the usual all-row bound ||G||_1<=2*3^H+1 remains valid, so one can take the minimum.

Let nonzero exponents be 0=s0<...<s_(M-1)=W. For each i<M-1, evaluating the prefix through s_i at 5 gives an odd nonzero integer divisible by 5^(s_(i+1)), as G(5)=5^e and the omitted terms are divisible by that power. Its absolute value is at most 5^s_i ||G||_1. Thus each successive gap <=B, where B=max{b>=0 integer:5^b<=min(2^(H+L+1)+1,2*3^H+1)}. In particular B<=X+floor((L+1) log_5 2). The last gap from W to e is EXACTLY X; do not pay B for it. Summing yields
**e<=X+(I-1)B <= X+[(1+K/L)^L-1] [X+floor((L+1) log_5 2)].**
Since L<=H< X log2 5 and log_5 2<1, floor((L+1)log_5 2)<=X, so B<=2X and e<=X(2I-1). For fixed L this improves the leading coefficient 3X+1 to X+O(L), while also removing the extra payment for the final gap. For L=1 use section 4's stronger X+(X-1)K. For K=0 use e=X. All bounds are in terms of actual X,K,L,I or H, no imposed ceiling. The proof works with arbitrary height, number of roots, and branching, but depends on exact unique-supplier forest; no claim for all collision-marked models. In the broad antichain regime the old grouped bound may be stronger; take the minimum of compatible bounds.

## 6. Verification, reproduction, remaining problem

Executed each of the following twice in the JavaScript runtime, compared exact JSON results. All integer arithmetic in divisibility/coefficients uses BigInt or exact small integers. Synthetic forests may contain composite/repeated labels and are not actual H2 solutions. The abstract charge posets enforce cut inequalities by selecting a sufficient X; these are implication tests, not realizability certificates. Some small local exact sources have no positive sites.

- [audit.mjs](audit.mjs), commit e9c2ff9a35f7815234bd046b5ae86f37f07341df; [verification.json](verification.json), c85f089ae358e7e461b33a7c480d407d736e50b2. 700 synthetic forests,23858 weighted cuts,23859 congruences/norms/signs each,478 lattice checks,238284 integer budget implications,18959 first crossing controls,700 DAG and chain count controls,3 local closures,1 actual weighted cut.
- [recurrence_audit.mjs](recurrence_audit.mjs), 232230654d1e852253f84788d995b9c1a6f82cb7; [recurrence_verification.json](recurrence_verification.json), ec584c59161a9d28370d2307753e1328e647d36a. 2000 abstract posets,20842 positive-site recurrences and single-cut controls,83899 thresholds,2000 path bounds,232 single-chain checks,300 grouped recursions. Rank integer controls are auxiliary only, not independent proof of primality/equality restrictions.
- [width_audit.mjs](width_audit.mjs), bdc7783e65ef5df72b4999c9cfeb93826a5b26b4; [width_verification.json](width_verification.json), 3d228d0474e8e7bee26337966567a7371f292354. 1405 finite forests,1405 coefficient norms/ideal-support/degree/parity checks each,4615 active-leaf counts,16 exact numeric source cases (may be synthetic),1 prefix gap and 16 integer cap checks. Three scripts' finite tests do not establish the universal theorems, which are proved above.

Reproduce from report directory:
```
node audit.mjs > /tmp/cumulative-audit.json
cmp verification.json /tmp/cumulative-audit.json
node recurrence_audit.mjs > /tmp/cumulative-recurrence.json
cmp recurrence_verification.json /tmp/cumulative-recurrence.json
node width_audit.mjs > /tmp/cumulative-width.json
cmp width_verification.json /tmp/cumulative-width.json
```
Local command-v lean/lake/elan returned absent. No new Lean kernel or axiom verification, no official submission, no old repository writes. All new results M/C only.

O: original H2 and Erdős 1052 remain OPEN. No absolute cap on a,e,X,K,L or I. The prior width result is not counted as new; active-path coefficient bound and exact path-charge cut are the refinements. Need to constrain actual transfer X and/or exploit simultaneous source restrictions to exclude wide charged forest with growing incomparable paths. Do not assume a fixed width or a bounded X. This is a structural necessary condition, not a complete proof or a new known unitary perfect number.
