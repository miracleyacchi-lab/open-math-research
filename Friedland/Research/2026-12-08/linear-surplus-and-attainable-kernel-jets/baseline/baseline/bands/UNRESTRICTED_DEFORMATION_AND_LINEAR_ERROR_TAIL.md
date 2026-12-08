# Unrestricted deformation: audit and an exact linear-error square tail

2026-12-08 JST. Independent audit of the root's properness argument and its
arithmetic consequences. The old full-surplus detectors suffice for the main
theorem here. No new maximal-reserve determinant is assumed in Sections 1–5.
This proves a stated tail of the original square parent; it does not settle
all widths or supply a geometric Lean theorem.

The source snapshot is `main` commit
`042f31c8f89d9b3c4906a3b42063079875451b36`, ledger
`5922768b7cc4a26b8ca3d50aee2533eca06d16ec`.
See `SOURCE_PROVENANCE.json` for source paths and hashes. The source
`EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Sections 3, 5, and 6.3, explicitly
provides full-surplus detectors in both parities for
\(0<\gamma\le s-3\), with the appropriate congruence. The earlier
fixed-point criterion is for every subspace of the entire core conormal,
not only its fully reserved sector.

## 1. Properness audit: the quantifiers that matter

Let \(M\) be the irreducible affine space of all ordered actual mixed
factor triples in dimensions \((a,h,h)\). Let \(E\) be the fixed dual
core tensor space. The core equations give a polynomial bundle map
\(T_\mu:E\to F\), and \(K_\mu=\ker T_\mu\). There is no
constant-rank assumption on \(T_\mu\).

For a positive integer \(\gamma\), set

\[
\mathcal G=\{(\mu,V)\in M\times\operatorname{Gr}(\gamma,E):
T_\mu(V)=0\}.
\tag{1}
\]

This is closed: it is the zero locus of the tautological rank-\(\gamma\)
subbundle map to \(F\). The projection \(\pi:\mathcal G\to M\)
is projective. The assertion remains true when \(\dim K_\mu\) jumps.

Fix an actual pure head block \(p\) in a radial-elimination chart. The
chart denominator depends only on the pure head data, so it remains
nonzero when \(\mu\) varies. Let \(H_p(\mu)\) be the homogeneous
strip matrix, with \(c\) columns, and \(Q_p(\mu)|_V\) the actual
core response on the tautological plane. Define

\[
U_p=\{(\mu,V)\in\mathcal G:
\operatorname{rank}H_p(\mu)=c,
\ \operatorname{rank}[H_p(\mu),Q_p(\mu)|_V]=c+\gamma\}.
\tag{2}
\]

Both conditions are open. They express injection of the homogeneous map
and injection of the induced map from \(V\) to its \(\gamma\)-dimensional
cokernel. No arbitrarily chosen Schur entries occur. Using all admissible
pure blocks and all radial charts, \(U=\bigcup_pU_p\) is open in
\(\mathcal G\). Thus \(B=\mathcal G\setminus U\) is closed and
\(\pi(B)\) is closed in \(M\).

If one fixed tuple \(\mu_0\) has the universal detector property

\[
\forall V\in\operatorname{Gr}(\gamma,K_{\mu_0}),\quad
\exists p\quad \operatorname{rank}(\mathcal S_p|_V)=\gamma,
\tag{3}
\]

then \(\mu_0\notin\pi(B)\). Consequently (3) holds throughout the
nonempty Zariski open \(M\setminus\pi(B)\) of the unrestricted mixed
parameter space. Equivalently, a finite pure-block subcover exists on the
projective fiber over \(\mu_0\), and those frozen blocks still cover
all relevant planes on a neighborhood in \(M\).

The fixed-tuple Borel theorem in the pinned source supplies exactly (3).
It does not merely supply one detector for each vector, a single selected
plane, or independent detectors using different final mixed tuples. That
distinction is essential.

There is one qualification: if \(\dim K_\mu<\gamma\), (3) is vacuous.
In the present application we intersect with an expected-core open on
which \(\dim K_\mu=Z>\gamma\). Every smaller residual subspace can
then be extended to a \(\gamma\)-plane in the same \(K_\mu\).
Thus every residual \(S\) admits an actual block of rank
\(\min(\gamma,\dim S)\), and successive blocks have stack rank
\(\min(\gamma q,Z)\). Their nonzero minors coexist with the original
cross-head reconstruction opens on the irreducible pure-block parameter
space. A point is not deleted from an overlarge witness anywhere in this
argument.

The geometric fact used is that a projective morphism is proper and thus
universally closed: Stacks Project, [Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
and [Tag 01W0](https://stacks.math.columbia.edu/tag/01W0).

## 2. The unrestricted expected-core open exists in both parities

Let

\[
a=2s+1\ge13,\qquad \nu\in\{1,3\},\qquad
h_\nu=(a-2+\nu)/2,\qquad
0<\gamma\le s-3,\qquad \gamma\equiv-a\nu\pmod4,
\]

and put \(k=(a\nu+\gamma)/4\). Then \(k<a\). Generic actual first
factors are therefore independent in the unrestricted first factor.
Also

\[
k-1\le(h_\nu-1)^2.
\tag{4}
\]

For example, using \(\gamma\le(a-7)/2\), eight times the difference
in (4) is at least \(2a^2-15a+33\) for \(\nu=1\), or
\(2a^2-11a+17\) for \(\nu=3\). Both quadratics are strictly positive.

Normalize the mixed first factors to distinct basis vectors. In an
unmarked first slice the \(k\) long products span \(k\) dimensions.
In a marked slice the own matrix tangent contributes \(2h-1\)
dimensions, and the other \(k-1\) actual products have independent
images in the \((h-1)^2\)-dimensional quotient by that tangent.
The marked slice has dimension \(k+2h-2\). These finitely many product
rank opens intersect, yielding

\[
\boxed{\dim T_{\rm core}=k(a+2h-2),\qquad
Z=ah^2-k(a+2h-2).}
\tag{5}
\]

This is an actual-factor argument; no generic subspace or pair-capacity
substitution is used. Intersect its nonempty open with the transferred
detector open from Section 1. One unrestricted mixed tuple now has both
the full detector property and the expected core dimension.

This explains precisely why the old fixed-support core inequalities are
unnecessary for the new theorem. Their restricted-model bounds remain
correct but do not constrain this unrestricted intersection.

## 3. Exact parity tails using only the old detectors

Define

\[
C=a(a-2)^2,\qquad
G_\nu=\max\{g>0:g\le s-3,\ g\equiv-a\nu\pmod4\}.
\tag{6}
\]

Both caps exist for every odd \(a\ge13\). Put

\[
K_\nu=(a\nu+G_\nu)/4,\qquad
Z_\nu=ah_\nu^2-K_\nu(a+2h_\nu-2),
\]

\[
\boxed{M_\nu=h_\nu+2\left\lceil Z_\nu/G_\nu\right\rceil.}
\tag{7}
\]

**Theorem.** For every integer \(m\ge M_\nu\) with
\(m\equiv h_\nu\pmod2\), the original tangent map spans at exactly

\[
\boxed{R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil}
\tag{8}
\]

actual points. In particular both parities are covered for every

\[
\boxed{m\ge M_{\rm direct}:=\max(M_1,M_3)-1.}
\tag{9}
\]

**Proof of the point count.** For \(m=h+2q\), \(r=aq+k\), and
\(\gamma=4k-a\nu\), direct expansion gives

\[
4Z=C-\gamma(2a+\nu-4),\qquad
r(a+2m-2)-am^2=\gamma q-Z.
\tag{10}
\]

At (7) the slack is \(G_\nu\lceil Z_\nu/G_\nu\rceil-Z_\nu\),
which lies in \([0,G_\nu-1]\). The denominator is larger than
\(G_\nu\), so this count is precisely the ceiling in (8).

At every later width of this parity, the critical surplus is the least
integer in its residue class above \(C/(a+2m-2)\). It stays positive
and never increases. Thus it is one of \(G_\nu,G_\nu-4,\ldots\),
down to its smallest positive residue. Each such surplus satisfies the
old detector hypotheses, the unrestricted core hypotheses in Section 2,
and \(\gamma q-Z=\sigma\ge0\). The actual stack therefore spans
at this width's own critical point count. This argument handles all
integer carries; it does not extend one fixed \(k\) beyond its ceiling
interval.

Finally, \(M_1\) and \(M_3\) have opposite parity. The integer one
below their maximum belongs to the other already covered parity, proving
(9). \(\square\)

The bound \(Z/\gamma>s^2\) used in Section 1 follows directly from
(10), \(\gamma<a/2\), and \(a\ge13\):

\[
\frac Z\gamma>
\frac{(a-2)^2}{2}-\frac{2a-1}{4}>s^2.
\tag{11}
\]

In particular \(Z>\gamma\), and all block counts are positive.

## 4. The new error term is linear in the first dimension

Write \(j=s\bmod4\). The exact caps are

| \(j\) | \(a\bmod8\) | \(G_1\) | \(G_3\) |
|---:|---:|---:|---:|
|0|1|\(s-5\)|\(s-3\)|
|1|3|\(s-4\)|\(s-6\)|
|2|5|\(s-3\)|\(s-5\)|
|3|7|\(s-6\)|\(s-4\)|

For any \(G=G_\nu\), (7) is the least integer of parity \(h_\nu\)
at least

\[
T(G)=\frac{C}{2G}-\frac{a-2}{2}.
\tag{12}
\]

Thus \(T(G)\le M_\nu<T(G)+2\). Since
\(G_\nu\ge(a-13)/2>0\) for \(a\ge17\), (9) gives the explicit bound

\[
\boxed{M_{\rm direct}<
a^2+\frac{17}{2}a+123+\frac{1573}{a-13}.}
\tag{13}
\]

For example, the simpler sufficient condition

\[
\boxed{a\ge17\text{ odd},\qquad
m\ge\left\lceil a^2+\frac{17}{2}a+517\right\rceil}
\tag{14}
\]

covers both parities, because \(1573/(a-13)\le1573/4<394\).
The exact formula (7) is preferable for specific \(a\).

Consequently the original-square tail has the uniform form
\(m\ge a^2+O(a)\), improving the preceding proved
\(a^2+\sqrt{7/2}\,a^{3/2}+O(a)\) sufficient tail. This comparison
uses the pinned project result, not a literature-priority assertion.

## 5. An additional improvement from the already proved width-one border

The exact width-one criterion states

\[
\operatorname{Border}(a,m,1,r,l)
\iff2r\ge(a-l)(2m-l+1),\qquad1\le l\le a\le m.
\tag{15}
\]

For a proved \(\nu=1\) source, write \(m=s+2q\),
\(r=aq+k\). Adding \(l=s+1\) points has budget excess

\[
2r-s(2m-s)=2q+2k-s^2>0
\tag{16}
\]

by (11). At these widths, the critical one-width increment is either
\(s\) or \(s+1\). Indeed the unrounded rank increases by

\[
\frac a2-\frac{C}{2D(D+2)}\in(s,s+1),
\tag{17}
\]

because (11) makes \(D>a^2-2\), hence \(C<D(D+2)\).
The target surplus differs from the source surplus by \(-2\) or
\(+2\), respectively.

When \(j=1,2\), \(G_3=G_1-2\). At an opposite-parity target after
\(M_1\), either its critical surplus is at most \(G_3\), so Section 3
applies directly, or it is \(G_1+2\). In the latter case its predecessor
has surplus \(G_1\) and the critical increment is \(s+1\), so
(15)–(16) apply at precisely the critical count. For \(j=0,3\), the
direct cap \(G_3=G_1+2\) already makes \(M_3<M_1\).

It follows that an entirely old-input improved consecutive start is

\[
\boxed{M_{\rm border}=
\begin{cases}
M_1-1,&j=0,3,\\
M_1,&j=1,2.
\end{cases}}
\tag{18}
\]

This still has a worst-case coefficient \(17a/2\), but gives the
individual residue-class linear coefficients
\(13/2,9/2,5/2,17/2\), respectively, followed by \(O(1)\).
The four different ceilings are handled by (7) and (18), not replaced
by an asymptotic count.

## 6. Conditional arithmetic for the new maximal-star work

This section is only an interface for the concurrent geometric proof.
If full \(\nu=1\) detectors are additionally proved at
\(\gamma=s-1\) when \(j=0\), and at \(\gamma=s-2\) when
\(j=3\), then in every class one may choose

\[
G_*=G_3+2=(s-1,s-4,s-3,s-2)\quad\text{for }j=0,1,2,3.
\tag{19}
\]

All lower allowed \(\nu=1\) levels are already covered by the old
detector theorem. Let

\[
M_*=s+2\left\lceil
\frac{as^2-((a+G_*)/4)(a+2s-2)}{G_*}\right\rceil.
\tag{20}
\]

The same properness/core argument and Section 5 then cover every
\(m\ge M_*\). Since \(G_*\ge(a-9)/2\),

\[
\boxed{M_*<a^2+\frac92a+52+\frac{441}{a-9}.}
\tag{21}
\]

For \(a\ge49\), the simpler sufficient bound is
\(m\ge\lceil a^2+9a/2+64\rceil\). This is conditional on the two
new detector statements just identified; Sections 1–5 do not depend on
them.

## 7. Executed checks and remaining scope

`check_deformation_tail.py` checks the integer formulas, first critical
counts, subsequent carry levels, first-factor/core inequalities, the
opposite-parity border cases, and the exact cap table using integer
arithmetic. Its output is `DEFORMATION_TAIL_CHECKS.json`.
The theorem's universal content is the proof above, not an extrapolation
from these checks.

No new dense original Jacobian, geometric Lean compilation, official
submission, arbitrary-plane replacement, or point-deletion inference is
used. The original square parent outside these tails remains open at
the scope of this note. Small dimensions already closed by earlier
project results are not presented as newly solved.
