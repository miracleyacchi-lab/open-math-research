# Fixed-five-exponent forest structure: exact remaining obstruction

2026-12-07 JST. Structural continuation by `/root/even_source`.

## Status and relation to the accompanying report

This note does **not** prove fixed-five-exponent finiteness or the assigned H2. Its purpose is to record the structural route actually examined, the exact deductions that survive review, and the remaining hypothesis. The combined exceptional-row count and its explicit exponent bound are proved in `h2-further-proof-20261207/FIXED_E.md`; they are not counted again here as a separate discovery. The modulo-3 exception mechanism and the modulo-5 multiplier-variation route below are inherited from earlier reports.

The exact assigned target remains
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.
Its complete unchanged declaration is reproduced in `h2-further-proof-20261207/TARGET_H2.txt`, source blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. It includes even five-exponents, requires \(e\ge41\), and does not assume a bound on leaves, branching, labels, source-root count, or multiplier changes.

All elementary deductions below assume only positive exact balance

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,\qquad a,e\ge1, \tag{E}
\]

with \(P\) a finite set of distinct primes outside \(\{2,5\}\). In particular, they impose no parity restriction on \(e\).

## 1. Intrinsic rows and the actual counts

Every ordinary prime has valuation at most one on the right of (E). Consequently its supply on the left is unique, all ordinary factors of every \(p+1\) lie in \(P\), and those factors occur to exponent one. Write

\[
p+1=2^{h(p)}5^{w(p)}\prod_{q\in C(p)}q,
\quad h(p)\ge1,\quad w(p)\ge0. \tag{1}
\]

The complete ordinary child set is \(C(p)\). A prime has at most one ordinary parent, and every child is smaller than its parent. Thus these are finite rooted forests. A row is *pure* when \(w(p)=0\), and *charged* when \(w(p)>0\). The total five-charge satisfies

\[
W=\sum_{p\in P}w(p)=e-c,\qquad c=v_5(2^a+1)\ge0. \tag{2}
\]

The two counts in the existing R2 theorem are

\[
L=\#\{p:C(p)=\varnothing\},\qquad
J=\#\{p:C(p)\ne\varnothing,\ 2^{h(p)}5^{w(p)}\ne2\}. \tag{3}
\]

In particular, \(J\) counts pure internal rows of height \(h\ge2\), as well as charged internal rows. It is not the five-charge. This distinction is the main obstruction to obtaining R2's hypotheses merely by fixing \(e\).

The live `ForestCore.bounded_complexity` theorem, source blob
`f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6`, gives an explicit uniform bound on \(\max(a,e)\) under \(L\le L_0\) and \(J\le J_0\). The exact statement and recurrence were read from the saved `assigned_h2_live_R2.lean`; no new Lean kernel run is claimed. The combined count \(L+J\), its effective recurrence, and its equivalence to the required uniform exponent bound are handled in the accompanying `FIXED_E.md`.

## 2. The inherited parity mechanism, including its global scope

There is at most one \(q\in P\) with \(q\equiv2\pmod3\): each such row would supply 3, while its right-hand valuation in (E) is at most one. If this \(q\) exists, let \(r_q\) be its unique ordinary parent, when it has one. For every

\[
p\notin\{3,q,r_q\},
\]

the label \(p\) and every ordinary child of \(p\) are 1 modulo 3. Indeed, only \(q\) could supply the child 3, and only \(r_q\) could supply the child \(q\). Reducing (1) modulo 3 gives

\[
2\equiv2^{h(p)+w(p)}\pmod3,
\]

so \(h(p)+w(p)\) is odd. In a pure row, \(h(p)\) is therefore odd outside the three listed labels.

This is the exception mechanism already recorded in
`Reports/weighted-forest-alphabet-20261205/PROOF.md`, commit
`9b84d2f593b5f5045d41ec36a37db046d9d52a8c`, blob
`390d0e073bf6ae19d4dfa6351c71ed7bbe026b6f`. Its archived description was recovered from the cached ledger; the original file was not fetched anew during this continuation. The argument just given proves the global version directly from (E), so it does not multiply the bound by the number of components.

Since 3 is a leaf, there are at most **two pure internal rows of even height**. If \(a\) or \(e\) is odd, a source supplies 3 directly, so no such \(q\) exists and there are **no pure internal rows of even height**. The only possible pure even-height row in this latter case is the leaf 3 itself. These statements apply to both parities of \(e\); the improvement is explicitly conditional.

## 3. A separate leaf/internal interface

Define

\[
L_o=\#\{p:C(p)=\varnothing,\ w(p)=0,\ p\ne3\},
\]

\[
J_o=\#\{p:C(p)\ne\varnothing,\ w(p)=0,\ h(p)\ge3\text{ odd}\}.
\]

Let \(R_L,R_I\) count charged leaves and charged internal rows, respectively; let \(\delta=\mathbf 1_{3\in P}\); and let \(E_I\) count pure internal rows of even height. The exact partitions are

\[
L=L_o+R_L+\delta,
\qquad J=J_o+R_I+E_I. \tag{4}
\]

To justify the leaf partition, a pure leaf has \(p=2^h-1\). Primality forces \(h\) to be prime: a proper factor \(d\mid h\), \(1<d<h\), would give the proper divisor \(2^d-1\mid p\). The only even prime height is \(h=2\), giving \(p=3\). Thus all pure leaves other than 3 have odd height at least 3.

Equation (2) and the inherited parity mechanism yield

\[
R_L+R_I\le W,
\qquad E_I\le2,
\]

and hence

\[
\boxed{L\le L_o+W+1,\qquad J\le J_o+W+2,}
\tag{5}
\]

\[
\boxed{L+J\le L_o+J_o+W+3.} \tag{6}
\]

When \(a\) or \(e\) is odd, replace the final \(+3\) in (6) by \(+1\), and the final \(+2\) in the bound for \(J\) by 0.

These are bookkeeping consequences of the inherited lemma, not new uniform bounds. In conjunction with R2, they show that a bounded-\(e\) family with \(a\to\infty\) must satisfy \(L_o+J_o\to\infty\). Every row counted here is pure and its label is 7 modulo 8. This is the same necessary-growth conclusion integrated in `FIXED_E.md`, expressed separately for leaves and internal rows. It is not claimed as an additional independent theorem.

For completeness, if \(b\) is the number of branching vertices and \(r\ge1\) the number of components, ordinary edge counting gives

\[
b\le L-r.
\]

Thus the actual R2 critical set \(K\), consisting of leaves, branching vertices, and internal exceptions, satisfies

\[
|K|\le L+b+J\le2L+J-r
\le2L_o+J_o+2W+3. \tag{7}
\]

The last inequality uses (4), \(R_L+R_I\le W\), \(\delta\le1\), \(E_I\le2\), and \(r\ge1\). The ordinary support is nonempty under positive (E): if it were empty, \(5^e+1\), which is 2 modulo 4 and coprime to 5, would have to equal 2, contrary to \(e\ge1\). Again, (7) has an unbounded right side until \(L_o\) and \(J_o\) are controlled.

## 4. What remains on the pure unary paths

Mark every leaf, branching vertex, charged vertex, and existing label in \(\{3,q,r_q\}\). There are at most

\[
L+b+W+3\le2L+W+2 \tag{8}
\]

marked vertices. Every unmarked vertex has exactly one ordinary child, is pure, and has odd height. The connected components of the unmarked subgraph are finite unary paths. Each such path has a lowest vertex whose child is marked; unique ordinary supply makes the map to that marked child injective. Therefore the number of these paths is at most the number in (8).

For two consecutive unmarked vertices, write the upward step as

\[
p=2^h q-1,\qquad h\text{ odd}.
\]

Purity excludes residue 4 modulo 5 for both vertices, and ordinariness excludes residue 0. Reduction modulo 5 gives exactly the following possibilities:

| Child \(q\bmod5\) | Height \(h\bmod4\) | Parent \(p\bmod5\) |
|---:|---:|---:|
| 1 | 1 | 1 |
| 1 | 3 | 2 |
| 2 | 1 | 3 |
| 3 | 3 | 3 |

A path therefore contains a run of residue 1, at most one occurrence of residue 2, and a run of residue 3, with either run possibly empty. However, within the residue-1 run the heights may range over \(1,5,9,\ldots\); within the residue-3 run they may range over \(3,7,11,\ldots\). A bound on the number of residue changes is not a bound on the number of actual multiplier changes or exceptional rows.

This route is already present in the older multiplier-variation work: cached-ledger items M24 and M26, with M24's archived README blob `21198948e99502613266985fd3d2cee221234243`, and M26's report at commit `b07208f7117515a79867e19e54b4f9fcbd4e6429`, path `diagnostics/erdos1052-modular-scc-20261201/README.md` in `miracleyacchi-lab/open-math-agents`. Those conditional results retain a bound on deviations from selected **actual** height representatives. Their conclusions do not establish such a deviation bound from \(W\) or \(L\). Neither statement is being reproved or claimed as new here.

Even a constant multiplier gives a path-length bound depending on the starting prime, not immediately a uniform bound. For example, for fixed \(M\ge2\), the upward recurrence \(x_{i+1}=Mx_i-1\) is periodic modulo the starting prime \(x_0\) when \(\gcd(M,x_0)=1\); a later \(x_i\) is divisible by \(x_0\), contradicting primality if the path has grown. Applying this to changing multipliers requires an additional argument. Source integrality and the rational phase do not supply that argument in this note.

## 5. Small local checks and their exact limitations

The complete ordinary-prime component

\[
823\longrightarrow103\longrightarrow13\longrightarrow7
\]

has exact rows

\[
824=8\cdot103,\quad104=8\cdot13,\quad14=2\cdot7,\quad8=2^3.
\]

All four labels are prime; elementary trial division suffices. Its labels are distinct, it has unique ordinary supply, \(W=0\), \(L=1\), and \(J=2\). Its abundance product is \(2^{10}/823<2\). Thus the elementary inequalities \(J\le W\) and \(J\le L\) are not consequences of local prime-row admissibility, even including the abundance condition. The component \(43\to11\to3\), with rows \(44=4\cdot11\), \(12=4\cdot3\), \(4=4\), similarly shows that the bound of two pure even-height internal rows is attained for a locally admissible component.

These are **local components**, not exact (E) solutions and not certified full binary sources. They do not disprove any proposed uniform bound \(J\le f(L,W)\) for actual solutions. In particular, these finite examples cannot establish the existence of arbitrarily long paths. Their role is only to identify why the simplest attempted charge-to-complexity inequality is invalid.

## 6. The remaining quantifier

Fixing \(e\) bounds \(W\le e\). It bounds the number of charged rows and, by the inherited parity lemma, leaves only finitely many pure even-height anomalies. It does **not** currently bound either the number of pure Mersenne leaves or the number of pure internal rows of odd height at least 3.

To complete this approach, one still needs a uniform bound on their combined count for all exact (E) with the prescribed \(e\), or another theorem excluding the corresponding arbitrary forests. Bounds conditional on leaves, selected height representatives, support overlap, or a finite multiplier alphabet do not remove this quantifier. No source-compatible divergent family has been constructed, but none is excluded by the results proved here.

The all-positive-E finite Fermat-level exclusions in the accompanying `PROOF.md` remain valid and independent. They do not furnish the missing fixed-\(e\) count bound. This continuation therefore records a reviewed obstruction and sharp interfaces to the inherited theorem, rather than a proof of H2.
