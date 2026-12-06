# Limit forests and suppliers that escape to infinity

2026-12-06 JST. Research audit for a hypothetical bounded-transfer H2 sequence. Reference main: `ccd4855cae550cb595ef58a4bf8912323f249b6a`.

This note separates an elementary boundary lemma from consequences already established in earlier reports. It does not construct an infinite family, rule out all such families, or claim literature priority. The original H2 includes even five exponents.

## 1. Exact setting and prior reductions

Suppose, for contradiction analysis only, that there are genuine H2 balances

\[
(2^{a_j}+1)(5^{e_j}+1)\prod_{p\in P_j}(p+1)
=2^{a_j+1}5^{e_j}\prod_{p\in P_j}p
\]

with \(a_j\to\infty\) and bounded transfer

\[
X_j=v_5(2^{a_j}+1)+\sum_{p\in D_{2,j}}v_5(p+1).
\]

The charged-prefix theorem permits a subsequence on which \(X_j=X\), \(e_j=e\), and the complete five forest \(D_{5,j}=D_5\) are fixed. Set

\[
Y=\lfloor X\log_2 5\rfloor,\qquad T=5^X/2^Y\in(1,2).
\]

Write \(D_j=D_{2,j}\), and also fix \(c=v_5(2^{a_j}+1)\) by a finite further extraction. Then

\[
\sum_{D_j}w_p=K:=X-c,
\qquad F(D_j)=\frac{T}{1+2^{-a_j}}\longrightarrow T,
\]

where \(w_p=v_5(p+1)\) and \(F(S)=\prod_{p\in S}(1+1/p)\).

The [stable-source-core theorem](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/stable-source-cores-20261205/PROOF.md), blob `be7e7f6585e43989c027c27a02ad9328917d2ec1`, already gives a further subsequence with a finite set of stable true binary source roots. Its complete intrinsic forest is denoted by \(C\). Either the dyadic part of \(a_j\) escapes and \(C=\varnothing\), or the dyadic part is fixed and the stable roots are the ordinary factors of a fixed subsource \(2^g+1\). In the latter case \(a_j=g t_j\) with odd pairwise coprime escaping tails after thinning. The noncore true root sets can be taken pairwise disjoint. **Their descendant sets are not asserted to be disjoint.**

Independently diagonalize membership of every ordinary prime. We obtain

\[
D_\infty=\{p:\ p\in D_j\text{ for every sufficiently large }j\}.
\]

For each finite label cutoff, the whole prefix is eventually constant. Source-root membership may be diagonalized at the same time; it is already controlled by the stable-core extraction above.

## 2. Elementary boundary lemma: classify a fixed vertex's ancestry

### Statement

The following argument works for any sequence of finite complete ordinary prime forests with unique incoming supply and stabilized membership and source-root membership. Finiteness of \(C\) is needed only for the bounded-\(X\) consequences later.

Give \(D_\infty\) the intrinsic edges

\[
p\longrightarrow q\quad\Longleftrightarrow\quad
q\notin\{2,5\},\ q\mid p+1.
\]

Edges point from parent to child, so labels strictly decrease in their direction. Let \(C\) be the union of complete descendant trees of the stable true source roots. Every fixed \(p\in D_\infty\) belongs to exactly one of these cases:

1. **Stable source core.** Its upward parent chain reaches a stable true source root; equivalently \(p\in C\).
2. **Infinite fixed ancestry.** It is outside \(C\) and its upward chain in \(D_\infty\) is infinite. Its connected component has no finite root and has exactly one end.
3. **Finite ancestry followed by an escaping parent.** It is outside \(C\), its upward chain in \(D_\infty\) ends at a finite component root \(r\), and the actual ordinary parent \(s_j(r)\) in \(D_j\) exists eventually and satisfies

   \[
   s_j(r)\longrightarrow\infty.
   \]

Thus a finite component root in the limit need not be a true source root in any late host. Conversely, an infinite limit component need not correspond to a distinct actual source root in each host: different limit components may merge at ancestors whose labels tend to infinity.

### Proof

If \(p\in D_\infty\), all its ordinary children are fixed primes below \(p\), hence they occur in every sufficiently late \(D_j\). This proves downward closure. The same row factorization proves that its children and their multiplicities are intrinsic. Two distinct finite parents of the same child in \(D_\infty\) would both occur in one late \(D_j\), violating unique supply. A finite cycle would likewise occur in a late finite forest. Consequently the limit graph is a forest with at most one parent per vertex.

A stable true source root has no ordinary parent in any sufficiently late host, and hence none in the limit. Its descendant tree is finite, since every descendant is an ordinary prime at most that root. Therefore \(C\) is a union of entire finite limit components.

Any connected component with a finite root \(r\) consists entirely of descendants of \(r\), and so is finite. Conversely, a finite component has a maximal label and hence a root. In a component without a root, every vertex has a parent; following parents produces a strictly increasing infinite ray. The rays starting at any two vertices merge, since the two vertices are joined by a finite path in a tree and parentage is unique. Every infinite simple graph ray eventually goes upward: after a downward turn it could only continue through strictly decreasing labels. Hence the component has one end.

It remains to identify a finite root \(r\notin C\). Its source-root status is eventually false, while its membership is eventually true. Its supplier in every sufficiently late host is therefore an ordinary parent \(s_j(r)\). Fix any \(B\). A possible parent at most \(B\) belongs to a finite set of labels. None can belong to \(D_\infty\), because \(r\) has no finite parent in the limit. Each is eventually absent by membership stabilization. Thus \(s_j(r)>B\) for all sufficiently large \(j\). This is exactly \(s_j(r)\to\infty\). The three cases are exhaustive and disjoint. QED.

The same proof gives a useful local test: if a fixed vertex has a finite parent in the limit, its actual parent is that fixed prime eventually; if it has no finite parent and is not a stable source root, its actual parent escapes. Membership of the child alone never determines which alternative occurs.

## 3. Product convergence and infinite complexity: existing results

### 3.1 No real product mass is lost

This is not a new tail estimate. The [shared-frontier report, §2](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Reports/shared-frontier-ray-gap-20261205/PROOF.md), blob `79cbb39d346803f074777d37a10275bf7c46b122`, proves for any complete prime forest with total five charge at most \(K\), and \(M=2^b\),

\[
\sum_{p>M}\frac1p\le\frac{2(\pi(b)+K+2)}{2^b}=:U_K(b),
\]

and therefore

\[
0\le F(D_j)-F(D_j\cap[1,2^b])\le2U_K(b). \tag{9}
\]

The proof partitions the actual forest into disjoint paths starting at genuine leaves. At most \(K\) leaves have positive five charge; pure leaves are Mersenne primes with distinct prime exponents. Each high path segment contributes at most \(2/M\) to the reciprocal sum. The same report gives a charge-free exact rational smooth-grid tail. Neither estimate requires the set above the label cutoff to be a complete remaining forest.

At fixed \(b\), the prefix in (9) is eventually the prefix of \(D_\infty\). Letting \(j\to\infty\), then \(b\to\infty\), yields

\[
F(D_\infty)=T.
\]

This product is defined as the increasing limit of finite label-prefix products. The limit support is infinite: if it were nonempty and finite, its largest ordinary prime would remain in the reduced denominator of \(F(D_\infty)\), whereas \(T=5^X/2^Y\) has only a power of 2 in its denominator. The empty set has product 1 and is also impossible.

### 3.2 Infinitely many critical vertices are already known

The [critical-resolution primary report, §§3–4](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Research/2026-11-30/critical-resolution/CRITICAL_RESOLUTION.md), blob `c701ece27f475ba221771e22ca490eeb8a5d7bbb`, proves an effective next-critical-vertex bound from every actual complete prefix. It already draws the diagonal-limit consequence: critical vertices occur above every cutoff in the limit.

Here a critical vertex is a leaf, a branching vertex, or an internal vertex whose smooth multiplier differs from 2. Critical status depends on the fixed vertex's children, not on its parent. Escaping suppliers therefore do not invalidate that consequence. Since \(D_5\) is fixed and finite, arbitrarily high critical vertices belong to \(D_\infty\).

This does not prove termination of the next-event procedure. In fact its stated purpose is to describe the complexity a hypothetical divergent limit must have.

### 3.3 Finite-leaf rational limits already require two infinite components

The [unrestricted prime-ray original, Corollary 4](https://github.com/miracleyacchi-lab/open-math-research/blob/ccd4855cae550cb595ef58a4bf8912323f249b6a/Erdos1052/Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md), blob `a1a10db15bbd25d4c8230ed0fe81f08b15b26b96`, states precisely:

> An infinite successor-closed ordinary-prime forest with unique parents, finitely many leaves, and rational abundance has at least two infinite connected components.

This is existing work, not a new result of this audit. Every vertex has a descendant leaf, so finite leaves give finitely many components and finitely many branching vertices. Each infinite component is eventually one unary ray. One infinite component alone would make the entire abundance a nonzero finite rational factor times the irrational abundance of one prime ray. The cited original proves ray irrationality for arbitrary integer multipliers, not merely powers of 2.

At fixed \(X\), the limit has only finitely many positive five-charge vertices. Thus if it has finitely many leaves, its high part is a finite union of pure unary rays, with at least two infinite components. Its infinitely many critical vertices must then include infinitely many unary vertices of multiplier \(2^h\) with \(h\ge2\).

If the limit has infinitely many leaves instead, all but finitely many are pure Mersenne prime leaves. This is a necessary consequence of bounded five charge, not a proof that such a limit exists or a contradiction to known mathematics.

The global alternatives “infinitely many leaves” and “finitely many leaves with at least two infinite components” are exhaustive. Escaping finite-component attachments may coexist with either alternative; they are not a third disjoint global alternative.

## 4. Two explicit arithmetic consequences of the boundary lemma

### 4.1 Quantized loss of five charge

Nonnegativity and the fixed total charge imply

\[
W_\infty:=\sum_{p\in D_\infty}w_p\le K,
\qquad \kappa:=K-W_\infty\in\mathbb Z_{\ge0}. \tag{10}
\]

In particular the set of limit vertices with positive five charge is finite. Choose \(B_0\) containing all of them. For every fixed \(B\ge B_0\), prefix stabilization gives, in every sufficiently late host,

\[
\sum_{\substack{p\in D_j\\p>B}}w_p=\kappa. \tag{11}
\]

If \(\kappa=0\), the entire positive-five-charge vertex set is eventually fixed, not merely its low prefix. If \(\kappa>0\), the extra charged vertices have total charge exactly \(\kappa\), their number is at most \(\kappa\), and their minimum label tends to infinity after the fixed charged set is removed.

Equations (10)–(11) are elementary consequences made explicit here. They do **not** imply \(\kappa=0\). Real convergence of abundance products does not make five-adic valuations continuous.

### 4.2 A low leaf's unbounded ancestor can be a finite-depth jump

The low-leaf order-hull theorem supplies a fixed finite low-leaf alphabet at fixed \(X\). An unbounded actual source order among its ancestors therefore has a subsequence witnessed by one fixed leaf \(\ell\). That leaf cannot belong to \(C\): a core component is already an entire fixed actual source component. The boundary lemma leaves exactly two possibilities for this residual witness:

- Its fixed ancestors form an infinite ray in \(D_\infty\).
- Its fixed ancestry stops at a finite root \(r\), followed in each host by an escaping parent \(s_j(r)\).

In the second case write the genuine parent row as

\[
s_j(r)+1=2^{h_j}5^{w_j}rJ_j,
\]

where \(J_j\) is the product of the other ordinary children. It is odd, \(h_j\ge1\), and \(0\le w_j\le K\). Therefore

\[
2^{h_j}J_j\longrightarrow\infty. \tag{12}
\]

If the dyadic heights stay bounded, the ordinary sibling products must tend to infinity; after thinning, unbounded heights give the other possibility. This is a necessary escape cost, not an upper bound on either cost.

Consequently “a fixed low leaf has unbounded true source order” does not by itself imply that its fixed ancestors form an infinite prime ray. A moving parent with a large height or large sibling product is an additional possibility.

## 5. Boundaries that must be retained

- The limit is successor-closed and has at most one finite parent per vertex. It is not necessarily a union of complete trees rooted at stable true source roots.
- Pairwise disjoint true source-root sets across hosts do not imply disjoint descendant sets. Existing shared-frontier results expressly allow repeated fixed subtrees whose parents differ between hosts.
- Two infinite limit components can merge at moving high ancestors in every finite host. They need not correspond to two distinct source factors there.
- A finite limit leaf set does not imply that the actual leaf sets have stabilized: extra actual leaves can escape to infinity and have vanishing real abundance contribution.
- The exact source-root equalities hold separately in every finite host. Replacing their finite root products by a product of finite roots of the limit is not justified.
- Neither \(\kappa=0\), a bound on the escape cost in (12), nor finite attribution of low leaves to source orders follows from the current results.

## 6. Provenance and verification scope

The graph boundary lemma and (10)–(12) are elementary arguments written out in this audit. They clarify the interface between established stable source cores and prime-membership limits. No claim is made that they are absent from every unpublished file or from the mathematical literature.

Tail bounds, the finite-prefix next-event theorem, single-ray irrationality, the finite-leaf two-component theorem, fixed-\(X\) five-source finiteness, and stable-source-core extraction are existing results and are cited as such. Their original primary proofs were read; earlier computation logs and external analytic theorems were not all re-run or re-proved. No Lean build or H2 proof is claimed.
