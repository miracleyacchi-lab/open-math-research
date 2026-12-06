# Large cancellation levels: a global upper bound from actual forest labels

2026-12-06 JST. **M: elementary mathematical proof, independently reviewed. C: finite exact regressions in the companion files. The original H2 and Erdős #1052 remain open. No new Lean kernel acceptance is claimed.**

Starting main snapshot: `bba795aa993dcf136963f8159b15577bf1b2b572`. Starting Erdős ledger blob: `e317f1c663c86efdbb566773e700a8feea66b6d7`. The immediate predecessor is [Boolean cut cancellation](../boolean-cut-cancellation-20261206/PROOF.md), proof blob `0b137a2bff18df166a72a2415aa974c1d5f8a3ea`, report commit `253bb4789f00e360cc5d20b0f07f6799447107cb`. The elementary source identities and collision lemma needed here are reproduced below.

The new upper bound concerns **the number of vertices and base cuts supporting maximally frequent large-prime-power cancellation**. It is not an upper bound on the source exponents or on every cancellation factor. In particular, no small-gcd hypothesis is introduced.

## 1. Exact equation, source forests, and cuts

Assume integers a,e >= 1 and a finite set P of distinct primes outside {2,5} satisfy

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p.\tag{E}
\]

This is the unitary-perfect equation for the restricted class in which every odd prime other than 5 has exponent one. Both parities of e are included. The saved original H2 additionally imposes e >= 41 and other congruence exclusions; it has `Odd e -> e % 6 = 1`, not the assumption `Odd e`. The archived Lean source blob is `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`; its declaration is reproduced in [target_H2.txt](../../Research/legacy/phase9/target_H2.txt), text blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. Neither the whole Erdős problem nor all of H2 is replaced by a special parity case here.

Ordinary primes on the right of (E) have valuation one. Hence every such prime is supplied once by one source or one row p+1, with no repeated ordinary factor. A child q dividing p+1 is smaller than p. The dependencies therefore give two disjoint finite rooted forests. For either one choose

\[
(\beta,\gamma,n)=(2,5,a)\quad\text{or}\quad(5,2,e),
\qquad Q=\beta^n+1.
\]

Let S be its complete ordinary forest, with root product R_0 (empty product 1). For every vertex p write

\[
p+1=M_p\prod_{q\text{ child of }p}q,
\qquad M_p=\beta^{b_p}\gamma^{c_p},
\qquad b_p=v_\beta(p+1),\ c_p=v_\gamma(p+1).
\tag{1}
\]

Every M_p is even and at least 2. In particular the product of the children is strictly less than p. Put H(J)=sum_(p in J)b_p, W(J)=sum_(p in J)c_p, and c_src=v_gamma(Q). Define

\[
d=n-H(S),\qquad k=c_{\rm src}+W(S),\qquad
t=\gamma^k-\beta^d.
\]

The two source ratios multiply to 2 and each exceeds 1, giving

\[
1<\frac{\gamma^k}{\beta^d}<2,\qquad
d,k\ge1,\qquad \gcd(t,10)=1,\qquad
1\le t<\beta^d\le\beta^n<Q,
\qquad R_0=Q/\gamma^{c_{\rm src}}\le Q.\tag{2}
\]

An **ancestor ideal** A is a set of vertices containing every ancestor of each of its vertices. Its complement I=S\A is a union of complete descendant trees. Its **full frontier** F(A) consists of all roots of these remaining trees. Put

\[
h=H(I),\quad w=W(I),\quad j=k-w,\quad
V=\beta^h\gamma^w,\quad R=\prod_{p\in F(A)}p,
\]
\[
\Delta_A=V-R,\qquad u_A=\gamma^jR-\beta^{d+h},
\qquad g_A=\gcd(u_A,\Delta_A).
\tag{3}
\]

Telescoping (1) and using (2) gives Delta_A >= 0, u_A > 0 and

\[
u_A+\gamma^j\Delta_A=\beta^h t,\qquad
g_A=\gcd(t,\Delta_A)\mid t.\tag{4}
\]

For the gcd equality, any common divisor of u_A and Delta_A is coprime to beta, because u_A is; conversely any divisor of t and Delta_A divides u_A by (4). Thus no inverse of an ordinary prime is required. If I is empty, Delta_A=0 and g_A=t. For the uncut actual source A=empty, u_A=1 and g_A=1.

Let p_1,...,p_r be distinct frontier vertices and, for B subseteq [r], let A_B=A union {p_i:i in B}. These are the 2^r immediate Boolean cut choices; descendants exposed by these removals are not removed in the same choice. Write g_B=g_(A_B) and

\[
F_B=\prod_{i\in B}\frac{p_i+1}{p_i},\qquad
\mu_B=\prod_{i\in B}M_{p_i}.
\]

The root-replacement identity is

\[
\mu_B\Delta_{A_B}=V-RF_B.\tag{5}
\]

If F_B/F_C=a_0/b_0 in lowest terms, subtraction of (5) gives

\[
\gcd(g_B,g_C)\mid |a_0-b_0|.\tag{6}
\]

Indeed any common divisor divides (b_0-a_0)V and is coprime to V. In particular adjacent g_B are coprime. At distance two, the relevant difference divides p_i+p_j+1 for an add/add diagonal, and |p_i-p_j| for an add/remove diagonal. These facts remain true even if a cancellation prime equals an ordinary vertex label.

## 2. A density gap on every cube of dimension at least three

For m>1 dividing t define the support

\[
\mathcal C_m(A)=\{B\subseteq[r]:m\mid g_{A_B}\},
\qquad \rho_m(A)=|\mathcal C_m(A)|/2^r.
\tag{7}
\]

The definition is meaningful for composite m as well as prime powers. In the global count below, the chosen vertices will always be the **full** frontier.

**Lemma 1 (three-coordinate classification).** Suppose r >= 3. If rho_m(A)>3/8, then

\[
m\mid 2p_i+1\quad\text{for every }i,
\qquad \rho_m(A)=1/2.\tag{8}
\]

Consequently every such cube has either rho_m(A)<=3/8 or rho_m(A)=1/2. The statement r>=3 is essential.

**Proof.** The support is independent in the cube graph, by adjacent coprimality. In a three-dimensional cube an independent set has size at most four, and an independent set of size four is a parity class. To prove the latter assertion, its four vertices have twelve incident edges, exhausting every edge of this 3-regular cube. The complement is also independent; connectedness then identifies the two sets with the parity bipartition.

In either parity class the pairs at distance two yield, for each coordinate pair i,j, both divisibilities

\[
m\mid p_i-p_j,\qquad m\mid p_i+p_j+1,
\]

using (6). Their difference gives m|2p_i+1. If some selected root fails this linear congruence, fix that coordinate and any two other coordinates. Every face in this triple has at most three support points. These faces partition the full cube, proving rho_m(A)<=3/8. This proves the first part of (8).

If all roots satisfy the linear congruence, p_i and p_i+1 are units modulo m and (p_i+1)/p_i=-1 modulo m. The multiplier mu_B is also a unit. By (4)-(5), support membership is equivalent to V=R(-1)^|B| modulo m. If the support is nonempty, R is a unit because V is a unit. Exactly one parity satisfies the equality: both parities would imply 2R=0 modulo m, impossible since m is odd. Hence the support is one entire parity class. This completes the proof. Empty support is allowed when all roots satisfy the congruence but neither parity satisfies the base equation.

For r=2 a half-size support can force only m|(p_1-p_2) or only m|(p_1+p_2+1). It need not force either individual congruence m|2p_i+1. No width-one or width-two cube is included in (8).

## 3. The main forest bound: marked vertices consume root product

This theorem needs less than primality or equation (E). Consider any finite rooted forest whose vertex labels are odd integers p>=3, and whose rows have the form (1) with integer M_p>=2. Distinctness of labels is not needed in this section. Let R_0 be the product of its root labels.

For an odd integer m>=5 put

\[
F_m=(m-1)/2,\qquad
Z_m=\{p:m\mid 2p+1\},\qquad K_m=|Z_m|.
\]

Here Z_m is a set of vertices, and K_m counts vertices even if labels repeat. Compress the ancestor relation to Z_m: each nonroot marked vertex is joined to its nearest marked ancestor. Write c_m for the number of roots of this compressed forest, with c_m=0 when K_m=0.

**Theorem 2 (root-product upper bound).** For every such forest and every odd m>=5,

\[
\boxed{F_m^{K_m+c_m}\le R_0^2.}\tag{9}
\]

If K_m>0, then c_m>=1 and

\[
\boxed{K_m\log F_m<2\log R_0.}\tag{10}
\]

There is no assumption on depth, branching, source exponent, concentration of multipliers, or the smallness of a residual.

**Proof, step 1: antichains.** A row gives product(children)=(p+1)/M_p<p. Replacing any chosen vertex by all its children therefore decreases the product of labels. By induction, the product of any descendant antichain of p is at most p. Likewise the product of any antichain in the forest is at most R_0. This includes the empty antichain.

**Step 2: two marked vertices on one path.** If p is an ancestor of a proper descendant q, composition of the edge equations gives

\[
p=Aq-B,\qquad A\ge2,\quad 1\le B\le A-1.\tag{11}
\]

For an edge the coefficient is M_p times the product of the side children, and the intercept is 1. The stated inequalities are preserved by composition. If p and q are both marked, then

\[
2p+1=A(2q+1)-(A+2B-1),
\qquad m\mid A+2B-1.
\]

Since 0<A+2B-1<=3A-3, one has A>=(m+3)/3>(m+3)/4=(F_m+2)/2. Also q>=F_m and F_m>1. Therefore

\[
\frac pq=A-\frac Bq
\ge A-\frac{A-1}{F_m}
>\frac{F_m+1}{2}\ge\sqrt{F_m}.\tag{12}
\]

The last step is the arithmetic-geometric mean inequality. This uniform argument includes m=5 and m=7 without separate cases.

**Step 3: compress and telescope.** In the compressed marked forest let L,U,B_* denote the numbers of leaves, unary vertices, and vertices with at least two children. Counting its edges gives B_*<=L-c_m, so

\[
K_m+c_m\le U+2L.\tag{13}
\]

Assign to a marked vertex p the multiplicative charge p/(product of its compressed children). At a leaf this is p>=F_m. At a unary vertex it is greater than sqrt(F_m), by (12). At a branch it is at least 1, by step 1. Multiplying all charges cancels all nonroot marked labels and yields exactly the product of the compressed root labels, which is at most R_0. Thus

\[
R_0\ge F_m^{L+U/2}\ge F_m^{(K_m+c_m)/2}.
\]

This proves (9). When K_m>0, the extra factor F_m^{c_m}>1 gives (10). Empty forests and empty marked sets satisfy the non-strict form (9). Equality is possible, for example at the one-vertex forest p=3,m=7; the non-strict sign in (9) is intentional.

## 4. Count all exceptional base cuts, with no bound on the ideal lattice

Return to an actual source forest of (E). Use the full frontier in (7). For fixed m>=5 dividing t, call A exceptional at m if r=|F(A)|>=3 and rho_m(A)>3/8.

By Lemma 1, every frontier vertex of an exceptional A belongs to Z_m. A full frontier determines A uniquely: its complement is the union of the complete descendant trees rooted at that frontier. Every frontier is an antichain. Therefore

\[
\boxed{
\#\{A: A\text{ exceptional at }m\}
\le\#\{\text{antichains in }Z_m\}\le2^{K_m}.}
\tag{14}
\]

This is a count over **all** ancestor ideals, not over a preselected chain or a fixed Boolean cube. Selecting only some frontier vertices would not give the injection used in (14).

For m>=5 with gcd(m,10)=1, necessarily m>=7, and F_m^2>=m. If m>=Q^delta for delta>0, (9), R_0<=Q and this inequality give

\[
\boxed{K_m+c_m\le4/\delta,\qquad K_m<4/\delta\ (K_m>0).}\tag{15}
\]

For arbitrary odd m>=5, including m=5, the weaker elementary inequality F_m^3>=m instead yields K_m+c_m<=6/delta. The sharper (15) applies to every cancellation modulus considered here.

### Simultaneous control of every large prime-power level

Fix delta>0 and put M=max(5,Q^delta). Let E_delta be the set of base ideals A for which there exists a prime power ell^j dividing t, with ell^j>=M, such that A is exceptional at ell^j.

Consider only primes ell with ell^(v_ell(t))>=M. For each, let m_ell be its least positive power >=M. Then m_ell divides t. These representatives are pairwise coprime, so, if s is their number,

\[
M^s\le\prod_\ell m_\ell\mid t<Q,
\qquad s<1/\delta.\tag{16}
\]

If A is exceptional at a larger level ell^j, its support at m_ell contains that support, and so A is exceptional at m_ell too. Apply (14)-(15) to the representatives and take a union bound. This proves

\[
\boxed{|\mathcal E_\delta|<\frac1\delta\,2^{4/\delta}.}\tag{17}
\]

The bound is independent of n, the number of vertices, and the number of ideals. It counts **distinct base ideals admitting at least one exceptional large prime-power level**. It does not count cut-level pairs, the total number of individual cuts with large g_A, or low-density uses of large cancellation factors. No prime is included in (16) unless its available exponent in t reaches the threshold.

## 5. A zero region from distinct frontier labels

There is a stronger conclusion at levels at least the cube root of the source. Distinct marked positive labels, in increasing order, satisfy

\[
p_i\ge (m-1)/2+(i-1)m.
\]

For m>=5 the first three have product at least

\[
\frac{(m-1)(3m-1)(5m-1)}8
\ge\frac{168}{125}m^3>m^3.
\]

Every subsequent marked label exceeds m. Thus if a full frontier of size r>=3 is exceptional at m, its product exceeds m^r. Root replacement only decreases the frontier product, so

\[
\boxed{m^r<R\le R_0\le Q.}\tag{18}
\]

In particular, for every m|t with m>=max(5,Q^(1/3)), every full frontier of size r>=3 satisfies rho_m(A)<=3/8. Equivalently,

\[
\boxed{\mathcal E_\delta=\varnothing\quad\text{when }\delta\ge1/3.}\tag{19}
\]

This uses distinct ordinary labels, as guaranteed by (E). It excludes a high-density cancellation state; it does not exclude a large source exponent.

## 6. A sharpened product divisibility on every Boolean cube

For any r>=3 selected distinct frontier vertices, put N=2^r and

\[
E_{ij}=\operatorname{lcm}(|p_i-p_j|,p_i+p_j+1),\quad
c_Q=\gcd\bigl(t,\gcd_{i<j}E_{ij}\bigr),\quad
c_L=\gcd\bigl(t,\gcd_i(2p_i+1)\bigr).
\]

Here c_L divides c_Q: an odd common divisor of all 2p_i+1 divides both integers defining each E_ij. Then

\[
\boxed{\prod_{B\subseteq[r]}g_B
\mid t^{N/4}c_Q^{N/8}c_L^{N/8}.}\tag{20}
\]

To prove this fix ell|t and a level m=ell^j. Below the ell-adic level of c_L, adjacency gives support size <=N/2. Above c_L, Lemma 1 bounds it by 3N/8. Above c_Q, some fixed coordinate pair has m not dividing E_ij; each corresponding square has at most one support vertex by (6), giving <=N/4. Sum these three valuation ranges. Their total is

\[
\tfrac N4 v_\ell(t)+\tfrac N8 v_\ell(c_Q)
+\tfrac N8 v_\ell(c_L),
\]

the valuation of the right side of (20). This establishes divisibility, including powers of 3. The marked-count theorem deliberately excludes modulus 3, whereas (20) does not.

The preceding square-face bound was (t c_Q)^(N/4). Formula (20) improves it whenever c_L is smaller than c_Q. The size of c_L is not assumed: Sections 3-5 restrict how the large levels responsible for its worst case can occur across the entire forest.

### A stronger density bound at prime-power levels at least the square root

For a prime power m=ell^j>=5 dividing t, suppose m|c_Q. Divisibility of a least common multiple by a prime power means that at least one of its two inputs is divisible by that prime power. Fixing p_1, the condition m|E_(1i) therefore places every selected p_i in the two residue classes

\[
p_i\equiv p_1\quad\text{or}\quad-p_1-1\pmod m.
\]

Among distinct positive labels there are at most two less than m. If there are two, they sum to m-1; since both are at least 3, their product is at least 3(m-4)>m. Here m>=7 follows from gcd(m,10)=1. If there is only one, it is at least 3, and if there are none all labels are at least m. In every case, for r>=3,

\[
\boxed{m\mid c_Q\quad\Longrightarrow\quad m^{r-1}<R\le R_0\le Q.}\tag{21}
\]

Consequently a level m with m^(r-1)>=Q cannot divide c_Q. A coordinate pair witnessing this failure partitions the cube into squares with at most one support point each. Thus rho_m(A)<=1/4. In particular,

\[
\boxed{m=\ell^j\mid t,\quad m\ge\max(5,Q^{1/2})
\quad\Longrightarrow\quad \rho_m(A)\le1/4
\quad\text{for every full frontier }r\ge3.}\tag{22}
\]

For a frontier of known size r the threshold improves to Q^(1/(r-1)). This argument applies to each **prime-power divisor** of c_Q. It does not prove c_Q^(r-1)<Q for a general composite c_Q with several prime bases; such an inference from a least common multiple would be invalid.

## 7. A tempting capacity argument is false

One cannot charge every prime divisor of g_A as an ordinary-prime supply use. The known exact-E instance (a,e)=(18,4) has

\[
P=\{3,7,11,13,19,37,79,109,157,313\}.
\]

For its beta=2 source, d=6,k=3,t=61. The complete remaining forest I={7,19,37} has frontier {7,37}, h=6,w=1,j=2,R=259,V=320. Therefore

\[
\Delta=61,\quad u=25\cdot259-2^{12}=2379=61\cdot39,
\quad g=61,\quad L=39.
\]

The prime 61 divides neither the unitary-perfect integer nor any source/row on the supply side of (E). Thus residual cancellation need not consume ordinary-prime supply capacity. This refutes that proposed general-E implication; it is not a counterexample to H2, since e=4<41. All rows and the exact equality are verified in [HISTORY_AND_COUNTEREXAMPLE.md](HISTORY_AND_COUNTEREXAMPLE.md) and `audit.py`.

## 8. Exact scope, verification, and remaining obstruction

The main advance over the previous lower-height bounds is the actual upper bound (9) and its all-ideal consequences (17)-(19). It derives from the real label multiplication in the forest and uses neither a bounded frontier nor a conjectural small exceptional modulus. The affine path relation and the compressed forest prevent double counting of ancestor and descendant mass.

The missing step is substantial. These results do not show that a hypothetical large H2 solution must create any exceptional cut. Its full frontiers could have size one or two, or every large prime-power support could have density at most 3/8, or cancellation could accumulate through small levels. No contradiction between any of those possibilities and both full source equations is proved here. Hence no uniform bound on a or e, no uniform leaf bound, and no original-H2 proof follows.

The companion code tests exact integer inequalities and support counts on small actual local sources, known exact-E examples outside H2, relaxed complete prime forests, and general integer-labelled forests. These categories are recorded separately. The finite input limits belong only to the regressions, never to the theorem hypotheses. Independent mathematical and computational audits are included. No new Lean theorem, official submission, or assignment change is made.

For the preceding historical and external-literature audit, see the predecessor report's [HISTORY_AUDIT.md](../boolean-cut-cancellation-20261206/HISTORY_AUDIT.md), [RECENT_AUDIT.md](../boolean-cut-cancellation-20261206/RECENT_AUDIT.md), and [LITERATURE_AUDIT.md](../boolean-cut-cancellation-20261206/LITERATURE_AUDIT.md). This continuation does not assert that every old calculation or every external article has been independently rechecked anew.

Before publication a concurrent [private-coordinate packing report](../frontier-private-coordinates-20261206/PROOF.md), commit `7a3305b158384241478d3e47ed430ca7839164a0`, proof blob `2d71e99df3d15efc164516f64d82d2a196954c51`, appeared in the ledger. Its full published proof and verification output were read. It proves packing inequalities for arbitrary disjoint cut blocks, with conditional exponent bounds if protected moduli are large and residual products small. The present marked-vertex upper bound is a different conclusion. Its full-frontier density controls do not establish that those favourable blocks exist or that the required residual products are small. No combined H2 proof is inferred. The concurrent ledger addition is preserved in full.
