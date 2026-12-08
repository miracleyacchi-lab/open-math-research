# Friedland square parent: unrestricted deformation and a linear-error tail

2026-12-08 JST. Complete integrated paper proof and separately scoped mixed-map continuation. The original assigned parent is not fully solved; no geometric Lean proof is claimed. See README.md for the exact new range.

Every component below is included verbatim. Its internal relative paths are relative to the component location stated in the heading.


---

## Component 1: root/PARENT_QUANTIFIERS_AND_GRID.md

SHA256 `a50e7b5fb6c4b9268a542b2db368198213a7465256b40c6e029ec1be5f92c2b4`.

<!-- BEGIN COMPONENT: root/PARENT_QUANTIFIERS_AND_GRID.md -->
# From the actual tangent span to the assigned bounded square parent

2026-12-08 JST. This note records the exact bridge used by the new tail
theorems. It does not alter the assigned parent or infer it from a weaker
surplus statement. All tensor spaces are over the complex numbers.

The pinned parent source has Git blob
`bc73a94c5ea4f7cc354ad490763be63b21276e26`; an unchanged copy is supplied
as `sources/ASSIGNED_PARENT_CONTEXT.lean`. The relevant statement is its H2,
corresponding to
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.

## 1. Definitions

For positive integers a,m,r and actual factors
`x_t in C^a`, `y_t,z_t in C^m`, define the linear tangent map

\[
\begin{aligned}
\mathcal T_{x,y,z}:\bigoplus_{t=1}^r
(\mathbb C^a\oplus\mathbb C^m\oplus\mathbb C^m)
&\longrightarrow\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m,\\
(u_t,v_t,w_t)_t&\longmapsto
\sum_t(u_t\otimes y_t\otimes z_t+
x_t\otimes v_t\otimes z_t+x_t\otimes y_t\otimes w_t).
\end{aligned}
\tag{1}
\]

`Spans(a,m,m,r)` means that some actual factors make (1) surjective.
Its dual is injective precisely when the only trilinear form annihilating
all three tangent arms at every marked point is zero. This is the conormal
formulation used in the head/core proofs.

The critical count and ambient dimension are

\[
r=R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad N=am^2.
\tag{2}
\]

The denominator is the dimension of the tangent space at a nonzero
rank-one tensor: the three arms share two radial redundancies.
Friedland's Theorem 3.4 identifies the least point count with a surjective
tangent map with the generic tensor rank; Corollary 3.7 gives the lower
bound in (2). The square specialization of his Conjecture 5.1 is the
target generic-rank formula.

Primary source: Shmuel Friedland, *On the generic and typical ranks of
3-tensors*, arXiv:0805.3777v5, Theorem 3.4, Corollary 3.7, Conjecture 5.1,
<https://arxiv.org/pdf/0805.3777v5>.

## 2. The finite-grid witness follows from the original matrix

Suppose some complex actual factors make (1) surjective. Its coordinate
matrix has N rows and `r(a+2m)` columns. Select a nonzero N-square minor.
Every matrix entry is either zero or a product of two original factor
coordinates. Consequently its determinant is a nonzero polynomial P in
the original factor coordinates of total degree at most `2N`. Its degree
in each variable is also at most `2N`.

A polynomial whose degree in each variable is at most d cannot vanish
on all of `{0,1,...,d}^L` unless it is zero. Proof is by induction on L:
for each fixed choice of the first `L-1` variables, a univariate polynomial
of degree at most d has d+1 roots, so all its coefficients vanish on the
smaller grid; induction then kills every coefficient polynomial.

Apply this elementary lemma with `d=2N`. Some original factor tuple with
every coordinate in `{0,1,...,2N}` makes P nonzero. At this tuple (1)
remains surjective. These bounded coordinates are chosen once for the
format `(a,m)`, before choosing any tensor T. Therefore

\[
\exists x,y,z\text{ with coordinates in }\operatorname{Fin}(2N+1),
\quad\forall T,\quad\exists u,v,w:
\mathcal T_{x,y,z}(u,v,w)=T.
\tag{3}
\]

This is exactly the order of the existential and universal quantifiers in
the pinned parent. It is stronger than allowing the original factors
`x,y,z` to depend on T. The vectors `u,v,w` in (3) may depend on T, as the
parent permits. No finite-grid exhaustive search is necessary for this
existence argument.

## 3. Scope of this continuation

The new tail theorems prove `Spans` at the exact count (2), using actual
shared mixed points, literal head equations, and nonempty open
intersections. Section 2 then proves the bounded witness statement (3)
in those stated ranges. No extra marked point is deleted from an
overlarge witness to reach the critical count.

The parent also imposes `3<=a<=m`, the critical-range inequality,
the exclusion of odd square widths at a=3, a!=5, a!=6, and `(a,m)!=(7,8)`.
All new unbounded theorems have odd a>=13 or a>=49 and widths much larger
than a; their numerical range is compatible with those hypotheses.
This does not establish the parent's remaining smaller widths for
unbounded a. It also does not assert a Lean kernel proof of (1)--(3).

The project retains separate earlier results for even first dimensions
and the previously closed small odd dimensions. Those results have not
been silently replaced by the present tail theorem or relabeled as new.
<!-- END COMPONENT: root/PARENT_QUANTIFIERS_AND_GRID.md -->

---

## Component 2: root/OPENNESS_TRANSFER.md

SHA256 `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24`.

<!-- BEGIN COMPONENT: root/OPENNESS_TRANSFER.md -->
# Universal actual-head detection is open under unrestricted core deformation

2026-12-08 JST. This is a new argument in the current research continuation.
It uses the existing actual-head detector theorems as hypotheses. It does
not assert that a finite collection of matrix samples proves those hypotheses.
All varieties and vector spaces are over the complex numbers. Pairings are
algebraic bilinear pairings, without complex conjugation.

## 1. The fixed ambient formulation

Let `M` be an irreducible variety of actual mixed core factors. No fixed
support restriction is imposed on this variety. Let `E,W,R` be fixed finite
dimensional vector spaces, with `dim W=D` and `dim R=D+gamma`, where gamma
is a positive integer. Let

\[
C_\mu:E\longrightarrow F,\qquad K_\mu=\ker C_\mu
\]

be a matrix with regular entries in the mixed tuple mu. The dimension of
`K_mu` is allowed to jump. For each fixed actual pure head p, use actual
matrices

\[
H_{\mu,p}:W\longrightarrow R,\qquad
B_{\mu,p}:E\longrightarrow R.
\tag{1}
\]

Their entries are regular on a neighborhood of every point under discussion.
It suffices to have such matrices on a fixed nonzero radial-minor chart for
that p. A block is admissible when H is injective. On that open the intrinsic
residual map is

\[
S_{\mu,p}:K_\mu\longrightarrow R/\operatorname{im}H_{\mu,p},
\qquad v\longmapsto B_{\mu,p}v\bmod\operatorname{im}H_{\mu,p}.
\tag{2}
\]

In particular the number D is a fixed number of strip columns, not merely
the rank observed at a special tuple. Thus injection on a d-plane V is
exactly

\[
\operatorname{rank}H_{\mu,p}=D,
\qquad \operatorname{rank}[H_{\mu,p},B_{\mu,p}|_V]=D+d.
\tag{3}
\]

No arbitrary Grassmannian-valued residual map is substituted for (1).

## 2. Openness theorem, including dimension jumps

**Theorem.** Suppose that at one actual tuple mu0, for every subspace
`V subset K_mu0` of dimension at most gamma, some admissible actual head p
has `S_mu0,p` injective on V. Then the same statement holds for every mu in
a nonempty Zariski open subset of M containing mu0. Consequently any other
nonempty open in M, including an expected-core-rank open, intersects this
universal-detection open.

It is enough initially to assume that `dim K_mu0>=gamma` and every
gamma-plane is detected: any smaller plane extends to a gamma-plane in
`K_mu0` and is detected by the same head.

**Proof.** For each integer `0<=d<=gamma`, form the incidence variety

\[
\mathcal G_d=
\{(\mu,V)\in M\times\operatorname{Gr}(d,E):C_\mu V=0\}.
\tag{4}
\]

This is closed: on the Grassmannian the condition is the zero locus of
the bundle map from the tautological subbundle induced by C. Its projection
`pi_d:G_d -> M` is projective, hence proper and closed. This construction
requires neither constant rank of C nor a vector bundle with fibers K_mu.
For d=0 the Grassmannian is a point, G_0=M, and the good condition is
simply admissibility of a head. This includes the case K_mu0=0 without
an implicit assumption that some positive-dimensional fiber is nonempty.

For every fixed actual head p, (3) defines an open subset of G_d wherever
its chart is defined. At mu0 these opens cover the projective fiber
`Gr(d,K_mu0)`. A finite subcover supplies heads `p_1,...,p_L`. Intersect
their finitely many admissibility and chart neighborhoods in M, all of
which contain mu0. On the resulting neighborhood U, let B_d be the
complement in `G_d|_U` of the union of these good rank opens. It is closed.
Since the restriction of pi_d remains proper, `pi_d(B_d)` is closed in U.
It does not contain mu0. Its complement is therefore an open neighborhood
of mu0 on which every d-plane in the actual core kernel has one of these
fixed actual-head witnesses. If the fiber is empty the assertion is simply
vacuous, and the same argument still applies. Intersect the resulting
neighborhoods for the finitely many d. This proves the theorem. Irreducibility
of M gives the final intersection assertion. QED.

The only external geometric input in this proof is that a projective
morphism is proper and a proper morphism is universally closed. References:
The Stacks Project, tags [01WC](https://stacks.math.columbia.edu/tag/01WC)
and [01W0](https://stacks.math.columbia.edu/tag/01W0).

### What is and is not transferred

The property transferred is `for every residual subspace, some actual head
detects it`. The head may depend on the subspace. No claim is made that one
head detects every gamma-plane, which would usually be impossible. A finite
set of heads covers the relevant Grassmannian; successive different heads
may be chosen when stacking blocks. The proof does not assert that the
special support subspaces, the simplified monomial formulas, or the
dimension of the special core kernel persist under deformation.

If only rho independent residual rows have been proved, the theorem transfers
only rho-row detection. It does not upgrade rho to gamma when rho<gamma.

## 3. Why the width-two model satisfies the formulation

Let `A,B,C` have dimensions a,h,h and

\[
M=( (A\setminus\{0\})\times(B\setminus\{0\})
       \times(C\setminus\{0\}) )^k,
\qquad E=A^*\otimes B^*\otimes C^*.
\tag{5}
\]

The full three-arm core tangent at a mixed point `(x_l,y_l,z_l)` is

\[
A\otimes y_l\otimes z_l+
x_l\otimes B\otimes z_l+
x_l\otimes y_l\otimes C.
\]

Its annihilation equations, for all k points, define the polynomial matrix
C_mu. Thus K_mu is the entire actual core conormal.

Fix one pure width-two head containing a pure first-factor basis, head
parameters, and core tails. In that basis the literal one-slice conormal
representation and radial equations are (5)-(6) of the pinned
`EXTENDED_CORE_BORDER_AND_SCHUR.md`. Before radial elimination there are
`D0=a(2h+1)` strip/corner unknowns, `a(a-1)` radial equations, and `4k`
mixed-head equations. Set

\[
\nu=2h-a+2,\qquad \gamma=4k-a\nu.
\]

The raw homogeneous map has D0 columns and

\[
a(a-1)+4k=D_0+\gamma
\]

rows. The core-forcing columns are obtained from the same literal equations,
including both mixed core-tail correction terms. They are linear in the
core form and polynomial in mu once the fixed pure basis is chosen. This
raw matrix is already a valid instance of (1).

Alternatively freeze a nonzero full-row-rank radial minor of this fixed head.
Radial elimination leaves `a nu` free strip columns and `4k` rows. The radial
coefficients depend only on the frozen pure head, not on mu. Therefore this
chart and the fixed number `D=a nu` remain valid under unrestricted mixed
deformation. Both descriptions give exactly the same quotient rank condition.
They do not omit core-tail correction terms outside the special support.

The prior Borel theorem applies to the full K_mu0 at a fixed restricted
tuple, not just to its fully unused tensor sector. The unused sector enters
only to classify a hypothetical fixed point in the projective bad locus.
Once every lower-ideal plane has an actual detector at the same tuple, that
bad locus is empty in the entire Grassmannian of K_mu0. This verifies the
universal premise needed in Section 2.

## 4. Expected core rank on the unrestricted family

**Lemma.** If

\[
1\le k\le a,\qquad k-1\le(h-1)^2,
\tag{6}
\]

then generic actual mixed factors have tangent dimension

\[
k(a+2h-2),\qquad
Z:=\dim K_\mu=ah^2-k(a+2h-2).
\tag{7}
\]

**Proof.** Take independent first factors `e_1,...,e_k`. On each of the
`a-k` inactive first slices, the first tangent arms span the k marked
products `y_l tensor z_l`. These products are generically independent.
On the active slice i, its own two long arms span the matrix tangent
`B tensor z_i + y_i tensor C`, of dimension `2h-1`. The other `k-1`
products are generically independent in

\[
(B/\langle y_i\rangle)\otimes(C/\langle z_i\rangle),
\]

whose dimension is `(h-1)^2`. To verify nonemptiness of each such rank open,
fix the own nonzero pair, choose any `k-1` distinct quotient coordinate
products, and lift their two factors. Condition (6) allows this choice.
Every required pair-independence and quotient-rank condition is a nonempty
open in the same irreducible product of long-factor spaces, so they all
hold simultaneously. The slice rank sum is

\[
(a-k)k+k(2h-1+k-1)=k(a+2h-2).
\]

Each single-point tangent has dimension `a+2h-2`; the displayed value is
the maximal possible sum. A nonzero maximal minor proves that it holds
on a nonempty open of the unrestricted actual-factor space M. QED.

This is an unrestricted core calculation. It is compatible with failure of
expected rank on a smaller fixed-support family. In particular, the old
star-core deficit `a(k-1)` and the old pair-core reserve inequalities are
not necessary hypotheses after the openness transfer.

## 5. Stacking and the exact critical count

Assume a full-gamma universal detector is known at some tuple, with the
actual-head family of Section 3, and assume (6). Intersect the transferred
universal-detection open with the expected-core-rank open. For the resulting
common tuple, successive actual blocks reduce every current residual kernel
S by `min(gamma,dim S)`. Thus q blocks give core conormal dimension

\[
[Z-q\gamma]_+.
\tag{8}
\]

The finite determinant witnessing this stack is a nonzero polynomial on the
irreducible full actual-factor parameter space. Intersect its open with the
cross-head reconstruction opens from the pinned extended-core proof. These
cross-head coefficients are commutator matrices and do not acquire new
conditions on the core form when tails are nonzero. All blocks therefore
use the same mixed tuple and genuine rank-one factors in the original
tensor format.

Writing

\[
m=h+2q,\qquad r=aq+k,
\]

direct expansion gives the exact identity

\[
\gamma q-Z=r(a+2m-2)-am^2.
\tag{9}
\]

At the critical count `r=ceil(am^2/(a+2m-2))`, the right side is nonnegative,
so (8) is zero. This conclusion uses both the full-gamma theorem and the
unrestricted deformation; it is not justified by the old rho-only result
when rho<gamma.

The specific old detector range, new boundary extension, parity thresholds,
and remaining unproved widths are recorded separately. This general transfer
theorem by itself is not a proof of the entire assigned Friedland parent.
<!-- END COMPONENT: root/OPENNESS_TRANSFER.md -->

---

## Component 3: bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md

SHA256 `7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310`.

<!-- BEGIN COMPONENT: bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md -->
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
<!-- END COMPONENT: bands/UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md -->

---

## Component 4: geometry/HIGHER_OVERFLOW_FORMULA.md

SHA256 `9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6`.

<!-- BEGIN COMPONENT: geometry/HIGHER_OVERFLOW_FORMULA.md -->
# All inherited overflow degrees at the sparse interpolation nodes

2026-12-08. This is a characteristic-zero calculation for the actual radial
functional. It extends, rather than replaces, the first-two-overflow identity
in the frozen source `continuation/boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`
(Git blob `02fe959a108b774e65d0322438464e2f3eaacc64`). The literal equations are
those of `continuation/boundary/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`
(Git blob `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`).

## 1. Definition of the actual functional

Let

\[
a=2s+1,\qquad s\ge4,\qquad Q_a(T)=T^a+T-1.
\]

Use all roots of \(Q_a\) as nodes. They are nonzero and have distinct squares.
Indeed, a repeated root would satisfy both \(aT^{a-1}+1=0\) and
\(T=a/(a-1)>0\), which is impossible. For odd \(a\),
\(Q_a(T)+Q_a(-T)=-2\), excluding opposite roots.

Fix one node \(t\), and let \(P_t(X)=Q_a(X)/(X-t)\). The formal low-degree
functional from the pinned source is

\[
L_t(X^d)=
\begin{cases}
1,&d=0,\\
-t,&d=1,\\
0,&2\le d\le s,\\
(-1)^{d-s-1}t^d,&d\ge s+1.
\end{cases}
\]

The **actual** functional of the evaluations at the other \(a-1\) nodes is

\[
\ell_t(f)=L_t(\operatorname{rem}_{P_t}f).
\tag{1}
\]

In particular, formal high-degree values cannot be substituted without
performing this remainder operation. Below, every identity is in
\(\mathbb Q[t]/(t^a+t-1)\), so it holds at every node simultaneously.

## 2. Exact high moments

Write \(m_d=\ell_t(X^d)\). The low moments agree with \(L_t\) through
\(d=a-2\). At the next degree the pinned first-overflow formula gives

\[
m_{a-1}=-1-\mathbf1_{s\text{ even}}t^{a-1}.
\tag{2}
\]

Every other node is a root of \(Q_a\); hence the actual functional obeys

\[
m_{a+n}=m_n-m_{n+1} \qquad(n\ge0).
\tag{3}
\]

Consequently the only further nonzero moments needed by any pair of inherited
reserved tails are

\[
m_a=1+t,\qquad m_{a+1}=-t,\qquad
m_{a+n}=0\quad(2\le n\le s-3).
\tag{4}
\]

The range in (4) ends at degree \(3s-2\), the maximum product degree of the
inherited tails. No assertion about moments beyond the required range is
being substituted for their actual values.

## 3. Closed response formula

Let

\[
p=s+1+b,\quad 0\le b\le s-2,\quad 3\le L\le s+1,
\quad N=p+L-2,
\]

and put

\[
c(b,L)=\left\lfloor\frac{L+(b\bmod2)}2\right\rfloor-1.
\]

With \(D_t f(X)=(f(X)-f(t))/(X-t)\), the exact response is

\[
\boxed{\ell_t(D_tX^p D_tX^L)=
\begin{cases}
c(b,L)t^N,&N\le a-2,\\[2pt]
\bigl(c(b,L)-\mathbf1_{s\text{ odd}}\bigr)t^{a-1}-1,&N=a-1,\\[2pt]
\left(\lfloor s/2\rfloor-\lfloor b/2\rfloor\right)t^N,&N\ge a.
\end{cases}}
\tag{5}
\]

The last coefficient is positive: \(b\le s-2\). For the first line,
\(c(b,L)>0\) whenever \(L\ge4\); when \(L=3\), it is positive exactly when
\(b\) is odd. The middle coefficient may be zero, but the constant term is
always \(-1\); this column must not be deleted.

### Proof of the last line

The product has expansion

\[
D_tX^pD_tX^L=\sum_{d=0}^{N} C_d t^{N-d}X^d,
\]

where \(C_d\) counts the pairs \((u,v)\) with
\(0\le u<p,0\le v<L,u+v=d\). Since \(p\ge L\), this is the usual
increasing, constant, decreasing sequence. At every \(d\ge a-1\) it is
on the decreasing part:

\[
C_d=N-d+1.
\]

The formal functional gives \(c(b,L)t^N\), by the finite alternating sum
already proved in the pinned source. Set \(r=N-a\ge0\). The contribution
of the formal moments with \(d\ge a-1\) is

\[
(-1)^{s-1}\left\lceil\frac{r+2}{2}\right\rceil t^N.
\tag{6}
\]

By (2)--(4), their actual contribution is

\[
\begin{aligned}
&-(r+2)t^{r+1}
-\mathbf1_{s\text{ even}}(r+2)t^N
+(r+1)t^r(1+t)-rt^r\\
&\hspace{12pt}=\bigl(1-\mathbf1_{s\text{ even}}(r+2)\bigr)t^N,
\end{aligned}
\tag{7}
\]

where \(t^a=1-t\) was used. For \(r=0\), the last term of the first
line is zero, so the calculation also covers the first high overflow.
Subtracting (6) and adding (7) changes the formal coefficient to

\[
\begin{cases}
c(b,L)-\lfloor r/2\rfloor,&s\text{ even},\\
c(b,L)-\lceil r/2\rceil,&s\text{ odd}.
\end{cases}
\]

Substituting \(r=b+L-s-2\) and separating the parity of \(b\) reduces
both expressions to \(\lfloor s/2\rfloor-\lfloor b/2\rfloor\), proving
the last line of (5). The first two lines follow directly from the low
moments and (2).

## 4. Conversion to the literal mixed-head columns

For a reserved-reserved tensor with first covector \(\alpha\), the actual
starred radial relation is

\[
q_i(*)=t_i^{-3}p_i(*)+
\alpha_i t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L).
\]

After \(p_i(*)=t_i^3v_i\), the inhomogeneous column is therefore

\[
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix},
\qquad
f_i=t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L).
\tag{8}
\]

The two mixed core-tail terms vanish for these tensors because both long
covectors annihilate the star marks. They do not vanish for a tensor using
a star covector. For the latter case the exact formula from the same pinned
source, for \(3\le L\le s-1\), is

\[
\alpha\otimes b_*^*\otimes\chi_L
\quad\longmapsto\quad
\begin{bmatrix}0\\0\\-XD^{L-2}\alpha\\0\end{bmatrix}.
\tag{9}
\]

The fourth row in (9) is zero because its radial term and its actual
core-tail correction cancel. Formula (9), rather than (8), is required
in the full-face argument in `FULL_GAMMA_STAR_CORE.md`.

## 5. Reproducibility and scope

`verify_higher_overflow.py` checks (2)--(5) by exact polynomial arithmetic,
using the independent recurrence of remainders modulo \(P_t\), and records
the finite tested range in `HIGHER_OVERFLOW_CHECKS.json`. Those computations
are controls for transcription and signs. The proof above supplies the
all-dimensional statement.

The roots of \(Q_a\) are used to establish nonempty detector opens. They
do not restrict the final actual-factor parameter family to these nodes,
and the identities here make no direct claim about a whole stacked tensor
system or about the original Friedland conjecture.
<!-- END COMPONENT: geometry/HIGHER_OVERFLOW_FORMULA.md -->

---

## Component 5: geometry/FULL_GAMMA_STAR_CORE.md

SHA256 `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286`.

<!-- BEGIN COMPONENT: geometry/FULL_GAMMA_STAR_CORE.md -->
# Full residual detectors, star faces, and deformation of the mixed core

2026-12-08. All vector spaces and varieties are over \(\mathbb C\), and
annihilators use the bilinear algebraic pairing. This note proves an
arbitrary-dimensional statement for the actual width-two head family. The
frozen preceding bundle is not modified. Finite calculations accompanying
this note are controls, not the proof of its infinite range.

## 1. Statement and exact dependencies

Put

\[
a=2s+1\ge49,\qquad \rho=s-1,\qquad j=s\bmod4\in\{0,1,2,3\},
\qquad k=(3s+j)/4,\qquad \gamma=4k-a=\rho+j.
\tag{1}
\]

The two core factors \(B,C\) have dimension \(s\). In each choose a star
vector and \(\rho\) reserved coordinates. Initially take the \(k\) actual
mixed points to be

\[
(x_\mu,b_*,c_*),\qquad 1\le\mu\le k,
\]

with independent \(x_\mu\in A\), \(\dim A=a\). Let \(K_*\) be the
conormal of all their full core tangents.

**Theorem 1 (full residual detector at the star core).** Every
\(\gamma\)-plane \(V\subset K_*\) admits an actual pure head block whose
homogeneous strip map is injective and whose intrinsic residual map is
injective on \(V\). Its residual codomain has dimension exactly \(\gamma\).
Thus every subspace \(S\subset K_*\) admits a block of rank
\(\min(\gamma,\dim S)\) on \(S\).

**Theorem 2 (unrestricted mixed deformation).** On a nonempty open subset of
the unrestricted space of \(k\) actual mixed core tuples, the same universal
\(\gamma\)-plane detector statement holds. This open meets the open of
expected core rank. On their intersection the core conormal has dimension

\[
Z=as^2-k(a+2s-2).
\tag{2}
\]

Consequently \(q\) actual head blocks sharing one such mixed tuple can leave
residual core kernel of dimension \([Z-\gamma q]_+\). The usual original
cross-head reconstruction opens may be imposed simultaneously.

The exact pinned dependencies, all recorded in
`continuation/SOURCE_MANIFEST.json`, are:

| Content | Frozen source | Git blob |
|---|---|---|
| Actual radial and mixed equations; reconstruction | `boundary/sources/EXTENDED_CORE_BORDER_AND_SCHUR.md` | `4de8cff192e6416b8e4f0ffe8ad3154809bb13c4` |
| Actual overflow functional and star correction | `boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md` | `02fe959a108b774e65d0322438464e2f3eaacc64` |
| Ordinary one- and three-row groups and scaling | `boundary/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` | `52fb2523512efc953fce06af485ef3be0426ccae` |
| Closed bad locus and Borel stacking method | `boundary/sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md` | `342b903d35ead3ad12509c939e5bb651a46caf92` |
| Literal-equation checking engine | `joint/boundary_literal/PREVIOUS_LITERAL_EQUATIONS.py` | `924759da2370f5cb7aa7b0f077fff1b12762ffb9` |

The first dependency establishes the meaning of the actual head family.
We do not prescribe independent abstract Schur coefficients. The new
high-degree identity is proved in `HIGHER_OVERFLOW_FORMULA.md`. The
projection-labeling and zero-coefficient-gap arguments below are also
independently developed in the accompanying root proof notes.

## 2. The original equations and the two types of response

At distinct nonzero nodes \(t_i\) with distinct squares, use pure first
factors forming a basis and long pure factors

\[
y_i=(1,t_i,Y_i),\qquad z_i=(1,t_i^2,Z_i).
\]

For the core slice \(F_i\), the strip variables \(p_i\in C^*\),
\(q_i\in B^*\), and \(c_i\in\mathbb C\) satisfy, for \(l\ne i\),

\[
(t_l-t_i)p_i(Z_l-Z_i)+(t_l^2-t_i^2)q_i(Y_l-Y_i)
+(t_l-t_i)(t_l^2-t_i^2)c_i
=-F_i(Y_l-Y_i,Z_l-Z_i).
\tag{3}
\]

Writing the mixed first factors as the rows of \(X\), the four actual
mixed head equations are

\[
\begin{aligned}
&\sum_iX_{\mu i}p_i(c_*)=0,\\
&\sum_iX_{\mu i}\bigl(t_ip_i(c_*)+F_i(Y_i,c_*)\bigr)=0,\\
&\sum_iX_{\mu i}q_i(b_*)=0,\\
&\sum_iX_{\mu i}\bigl(t_i^2q_i(b_*)+F_i(b_*,Z_i)\bigr)=0.
\end{aligned}
\tag{4}
\]

Both correction terms in (4) are retained. Take the inherited full tail
lists, with arbitrary permutations of their reserved slots,

\[
Y=(t^{s+1},\ldots,t^{2s-1};t^3),\qquad
Z=(t^3,\ldots,t^{s+1};t).
\tag{5}
\]

The pinned radial elimination has one free strip coordinate per slice.
After \(p_i(*)=t_i^3v_i\), its homogeneous mixed matrix is

\[
H_X=\begin{bmatrix}XD^3\\XD^4\\X\\XD^2\end{bmatrix},
\qquad D=\operatorname{diag}(t_1,\ldots,t_a).
\tag{6}
\]

A reserved-reserved tensor with first covector \(\alpha\) has extra column

\[
Q_f(\alpha)=
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix}.
\tag{7}
\]

Here \(f_i=t_i^{-3}\ell_{t_i}(D_{t_i}X^pD_{t_i}X^L)\) for its assigned
tail powers \(p=s+1+b,L\). The vanishing of both correction terms in (7)
follows from the two reserved long covectors annihilating the marks.

For a B-star tensor \(\alpha\otimes b_*^*\otimes\chi_L\), with
\(3\le L\le s-1\) and \(X\alpha=0\), the actual extra column is instead

\[
R_L(\alpha)=
\begin{bmatrix}0\\0\\-XD^{L-2}\alpha\\0\end{bmatrix}.
\tag{8}
\]

Indeed \(\ell_t(D_tX^3D_tX^L)=-t^{L+1}\). The fourth row's radial
inhomogeneity is \(-\alpha_it_i^L\), and its core-tail correction is
\(+\alpha_it_i^L\); they cancel exactly. We shall use \(L=4\), so (8)
becomes \((0,0,-XD^2\alpha,0)^T\). This is the essential extra column in
the full star face.

## 3. Which invariant planes must actually be detected

Let \(M=\langle x_1,\ldots,x_k\rangle\), so \(\dim M=k\), and write
\(\delta=a-k\). Take in \(A\) the connected solvable group fixing \(M\)
pointwise, generated by shears from a complement into \(M\) and a
triangular group on that complement. In each of \(B,C\), take the analogous
group fixing its star pointwise, triangular on the \(\rho\)-dimensional
complement. These groups act on the full actual-factor family, which is
larger than the monomial specializations (5).

We have \(\delta\ge\gamma\). Explicitly, if \(s=4u+j\), then

\[
a-k-\gamma=u-j+2>0\quad(u\ge6).
\tag{9}
\]

If an invariant \(\gamma\)-plane contains a tensor \(F\) having a nonzero
contraction on some \(x\in M\), the first-factor shears produce all
\(\lambda\otimes F(x,-,-)\), \(\lambda\in\operatorname{Ann}(M)\).
These are \(\delta\) independent tensors annihilating \(M\), and \(F\)
is independent of them. This contradicts \(\delta+1>\gamma\). Hence
every invariant \(\gamma\)-plane lies in

\[
\operatorname{Ann}(M)\otimes B^*\otimes C^*.
\]

In this space the full core conormal condition is exactly the absence of
the \(b_*^*\otimes c_*^*\) component. The other core tangent conditions
are already killed by \(\operatorname{Ann}(M)\). The torus has distinct
weights on the product coordinate tensors. A fixed plane is therefore a
coordinate plane, and triangular/shear invariance makes its coordinates a
lower ideal. In both long chains the reserved indices are
\(0,\ldots,\rho-1\), followed by the star index \(\rho\).

There are precisely two types to consider.

1. **Reserved-only ideals.** All \(\gamma\) cells have both long indices
   less than \(\rho\).
2. **A single full star stripe.** If a B-star cell is present, lower closure
   forces all \(s=\rho+1\) cells \((0,b,0)\), \(0\le b\le\rho\).
   Its first and C indices must be zero, since otherwise its downward box
   has at least \(2s>\gamma\) cells. No other B-star cell is possible.
   A C-star cell cannot coexist with it, since the two axes have
   \(2s-1>\gamma\) cells. There are exactly \(j-1\le2\) additional
   reserved-only cells. The C-star case is the factor-swapped version.

Thus the extra star directions are not excluded by an unjustified reserve
argument: they are explicitly classified and detected below.

## 4. Consecutive projection responses

For the remainder of the new incidence construction, take the nodes to be
all roots of \(Q_a(T)=T^a+T-1\). Formula (5) of
`HIGHER_OVERFLOW_FORMULA.md` gives the exact actual responses through every
degree used here.

### 4.1 Reserved-only Ferrers projections

Let \(J\) be the projection of a reserved-only ideal onto its two long
indices, and write \(n=|J|\). The only new cases are \(n\ge s-2\);
then the number of extra first-index cells is

\[
E=\gamma-n\le j+1\le4.
\tag{10}
\]

Orient the two long factors so the first row length \(w=\lambda_0\)
satisfies \(w\ge n-\rho+1\). For \(n\le\rho\) this is automatic. For
\(n=\rho+t\), \(1\le t\le3\), one of the row length or row count must
be at least \(t+1\); otherwise \(n\le t^2\), impossible here. Transposing
the ideal and swapping the actual long factors is permitted.

Assign C offsets \(z_l=\rho-1-l\), meaning tail powers \(L_l=3+z_l\),
and B offsets

\[
b_0=0,\qquad b_i=\sum_{v=1}^{i}\lambda_v\quad(i\ge1),
\]

meaning powers \(p_i=s+1+b_i\). These are distinct valid B slots because
\(\max b_i=n-w\le\rho-1\). On the cells of successive rows the sums
\(b_i+z_l\) form disjoint consecutive intervals, whose union is

\[
[\rho-w,\rho-w+n-1].
\tag{11}
\]

If \(w=\rho\), shift all B offsets by one. The maximum shifted offset
is at most four, so it is still in the tail list. The only selected power
\(L=3\) is then in the first row, where \(b_0=1\); its formal coefficient
is positive. In every other case all selected \(L\ge4\). All selected
actual responses therefore have nonzero monomial coefficients except for
the allowed special degree \(a-1\) column, which retains its constant term.

The product degrees \(N=p+L-2\) form a consecutive interval
\([A,A+n-1]\). It contains \(a-1\), and its reduction after multiplying
responses by the common invertible factor \(T^3\) consists of:

- distinct high monomials \(T^N\), \(A\le N\le a-2\);
- one polynomial \(dT^{a-1}-1\), possibly with \(d=0\);
- consecutive nonzero multiples of \(T^r(1-T)\), starting at \(r=0\),
  for the degrees \(N\ge a\).

The high degrees and low degrees are disjoint. These polynomials are
independent: the special polynomial has a unique highest coefficient if
\(d\ne0\); if \(d=0\), its constant polynomial is independent of the
low polynomials divisible by \(1-T\). The monomials are then independent.
Evaluation of polynomials of degree less than \(a\) at the \(a\) distinct
nodes is injective. Denote the resulting response space by \(W_0\), so
\(\dim W_0=n\).

There is a consecutive gap of zero coefficients, within degrees
\(1,\ldots,a-1\), of length

\[
g=a-n-1.
\tag{12}
\]

Indeed the largest possible low degree is \(A+n-a\), and the smallest high
degree is \(A\). This also covers an interval ending at \(a-1\), when
there are no high overflow columns and the low part is just the constant.

### 4.2 Adding first-index levels without imposing incompatible monomials

For the roots of \(Q_a\), a nonzero polynomial \(F\) of degree less than
\(a\), with a consecutive zero-coefficient gap of length \(g\) inside
degrees \(1,\ldots,a-1\), has at least \(g+1\) nonzero node values.
To prove this, use Lagrange interpolation:

\[
F(T)=\sum_i\frac{F(t_i)}{Q_a'(t_i)}\frac{Q_a(T)}{T-t_i}.
\]

For \(d\ge1\), the coefficient of \(T^d\) equals
\(\sum_i [F(t_i)/Q_a'(t_i)]t_i^{a-1-d}\). A gap of length \(g\)
therefore gives \(g\) consecutive Vandermonde equations. They have no
nonzero solution supported on at most \(g\) of the nonzero distinct nodes.

It follows from (12) that every nonzero vector of \(W_0\) has node support
at least \(a-n\). The common multiplication by \(T^3\) does not change
node support. For each nonzero first level \(i\), let \(W_i\subset W_0\)
be the span of the responses of the cells at that level. Lower closure
ensures this containment. The total of their dimensions is \(E\).

Deleting at most \(E\) rows does not lower the rank of any \(W_i\) or of
\(W_0\), because

\[
a-n>E \quad\Longleftrightarrow\quad a>\gamma.
\]

Successively choose disjoint node sets \(S_i\), with
\(|S_i|=\dim W_i\), such that restriction \(W_i\to\mathbb C^{S_i}\)
is invertible. Take \(\alpha_0=\mathbf1\), and take \(\alpha_i\) to
be the indicator of \(S_i\). Then

\[
W_0+\sum_{i>0}\operatorname{diag}(\alpha_i)W_i
\tag{13}
\]

is a direct sum: restricting a relation to the complement of all \(S_i\)
first kills its \(W_0\) term; the disjoint sets then kill each remaining
term. Consequently full \(\gamma\)-column response independence is a
nonempty open condition on the freely chosen \(\alpha_i\).

Let \(\ell\le E+1\le5\) be the number of first levels. The conditions

\[
U=\langle\alpha_0,\ldots,\alpha_{\ell-1}\rangle,
\quad\dim U=\ell,\quad U\cap DU=U\cap D^2U=0
\tag{14}
\]

are another nonempty open: \(\alpha_i=T^{3i}\) witnesses them, since all
needed exponents are less than \(a\) and distinct. The two opens intersect
in the irreducible affine space of the \(\alpha_i\). Fix a choice in their
intersection, and denote (13) by \(F\), of dimension \(\gamma\).

### 4.3 Projections below the cutoff

When \(n\le s-3\), the ordinary detector proof in the pinned efficient-star
source applies directly with all \(\gamma\) residual rows. Its actual
degree requirement is \(s\ge n+3\), depending on the projection size.
Its ordinary-group range is \(5\gamma\le3a\), which holds by (9).
The independent first covectors can be completed in \(\ker X\), since
\(a-k\ge\gamma\). The proof only uses the long slots occurring in the
projection; their offsets fit inside the actual \(\rho\) reserved tail
slots. Thus it does not require a nonexistent \(\gamma\)-dimensional
long reserve when \(\gamma>\rho\).

## 5. Incidence for a whole reserved-only plane

For \(F,U\) from (13)--(14), choose the \(k\) rows of \(X\) generically
in \(U^\perp\). The actual augmented system is

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad (v,P)\in\mathbb C^a\oplus F.
\tag{15}
\]

For a nonzero projective unknown \([v,P]\), let \(r\) be the rank modulo
\(U\) of \(D^3v,D^4v,w,D^2w\), where \(w=v+P\). Such a point imposes
exactly \(kr\) linear conditions on the ordered rows of \(X\). The
projective rank strata have the following dimension bounds.

| Rank | Projective dimension bound | Reason |
|---|---:|---|
| 4 | \(a+\gamma-1\) | Entire unknown projective space |
| 2 or 3 | \(\gamma+\ell+6\) | One relation in \(\mathbb P^3\), one vector in \(U\), and a diagonal polynomial of degree four with kernel dimension at most four |
| 1 | \(2\ell+3\) | Each pair \((D^3v,D^4v)\), \((w,D^2w)\) has affine solution family of dimension at most \(\ell+2\) |
| 0 | Empty | (14) first forces \(v=0\), then \(P=0\) |

For clarity, the rank-at-most-three relation is

\[
(AD^3+BD^4+C+ED^2)v=u-(C+ED^2)P,
\quad [A:B:C:E]\in\mathbb P^3,\quad u\in U.
\]

The polynomial \(AT^3+BT^4+C+ET^2\) is nonzero and has at most four node
zeros. Its affine incidence dimension is at most
\(3+\gamma+\ell+4\); projectivizing the nonzero unknown subtracts one.
For rank one, a relation between \(D^3v,D^4v\) has coefficient polynomial
\(T^3(A+BT)\), with at most one node zero. The other pair has coefficient
\(C+ET^2\), with at most one node zero since squares are distinct. Ignoring
the additional constraint \(w-v\in F\) only enlarges the dimension bound.
At rank zero, \(D^3v,D^4v\in U\) force \(v=0\) by \(U\cap DU=0\).
Then \(P,D^2P\in U\) force \(P=0\) by \(U\cap D^2U=0\).

Writing \(s=4u+j\), \(u\ge6\), gives

\[
4k=a+\gamma,\qquad 2k-\gamma=2u+1\ge13,\qquad k\ge18.
\]

Since \(\ell\le5\), every stratum dimension is strictly smaller than
\(kr\). The projective incidence therefore cannot dominate the space of
\(X\), and generic \(X\) makes (15) injective. This proves homogeneous
rank \(a\) and residual rank \(\gamma\) on the entire coordinate plane,
using one actual \(X\). The resulting square augmented matrix also forces
\(\operatorname{rank}X=k\), because its rank is at most four times
\(\operatorname{rank}X\).

## 6. The star stripe and its at most two extra cells

Consider the B-star type from Section 3. Assign its base C coordinate power
\(4\), and give the reserved B coordinates powers in descending order

\[
p_b=a-2-b,\qquad 0\le b\le\rho-1.
\]

The full reserved part of the base stripe has consecutive product degrees
\(s+3,\ldots,a\). The B-star column is exactly (8) with \(L=4\).
If the projection has additional C columns of heights \(\lambda_c\),
their total height \(e\) is at most two. Give the successive extra C
columns powers

\[
L_c=4+\sum_{v=1}^{c}\lambda_v.
\tag{16}
\]

These powers are at most six and fit the actual list. Their product-degree
intervals append consecutively to the base interval: the whole ordinary
projection has degrees \(s+3,\ldots,a+e\). Its response space \(W_0\)
has dimension \(n=\rho+e\), with exactly the zero-coefficient gap of
Section 4. The number of extra first-level cells is
\(E=\gamma-1-n=j-1-e\le2\).

Apply Section 4.2 to the \(\gamma-1\) ordinary columns. They can be made
independent, with response space \(F\) of dimension \(\gamma-1\). There
are \(\ell\le3\) first covectors, including \(\alpha_0=\mathbf1\).
In addition impose the open conditions

\[
U\cap DU=0,\qquad
U\oplus D^2U\oplus\langle D^4\mathbf1\rangle
\text{ is a direct sum}.
\tag{17}
\]

They are nonempty: \(\alpha_i=T^{3i}\), \(0\le i<\ell\le3\), has
the required distinct exponents. Therefore (17) intersects the ordinary
response-independence open.

Let \(\lambda\) be the coefficient of the single B-star tensor. The
actual system, including its cancellation in the fourth row, is

\[
XD^3v=XD^4v=X(v+P-\lambda D^2\mathbf1)=XD^2(v+P)=0.
\tag{18}
\]

Here \(P\in F\), \(\dim F=\gamma-1\), and the rows of \(X\) lie in
\(U^\perp\). Put \(w=v+P\). The four vectors modulo \(U\) are

\[
D^3v,\quad D^4v,\quad w-\lambda D^2\mathbf1,\quad D^2w.
\]

Rank four still has dimension at most \(a+\gamma-1\). For rank two or
three, a relation gives

\[
(AD^3+BD^4+C+ED^2)v
=u-(C+ED^2)P+C\lambda D^2\mathbf1.
\]

The same count bounds the projective stratum by
\(\gamma+\ell+6\), since \(\dim F+1=\gamma\).

For rank one the first pair gives the same \(\ell+2\) affine bound for
\(v\). A relation between the last two vectors gives

\[
(C+ED^2)w=C\lambda D^2\mathbf1+u.
\]

The parameters are one projective relation, one scalar \(\lambda\),
\(\ell\) coordinates of \(u\), and at most a one-dimensional kernel.
Thus the \((w,\lambda)\) family has affine dimension at most \(\ell+3\).
The projective rank-one bound is \(2\ell+4\le10\).

At rank zero, (17) forces \(v=0\). Then
\(P-\lambda D^2\mathbf1\in U\), \(D^2P\in U\). Multiplying the first
inclusion by \(D^2\) and using the direct sum in (17) gives \(P=0\) and
\(\lambda=0\). There is no nonzero projective rank-zero unknown.

All these bounds are strictly below \(kr\) under (1), so (18) is
injective for generic \(X\). This proves the full stripe detector,
including both possible types of ordinary extras. Swapping the entire
actual B and C factors proves the C-star case; no omission of a core-tail
correction is involved in this symmetry.

## 7. One fixed mixed tuple and the Borel conclusion

Every constructed \(X\) has rank \(k\); the independent first covectors
used by its ideal lie in \(\operatorname{Ann}(\operatorname{rowspan}X)\).
Extend those covectors to a basis of this \(\delta\)-dimensional
annihilator. A change of basis in \(A\) sends the ordered mixed first
vectors to any fixed ordered independent tuple and the selected covectors
to the designated first coordinate covectors of its annihilator. This
transports the actual pure factors as well. Both long mixed factors are
already the fixed stars. Thus every coordinate ideal has a witness for
exactly the same fixed mixed tuple; unrelated planes or residual row spaces
are not identified.

In \(\operatorname{Gr}(\gamma,K_*)\), the locus of planes on which every
admissible actual head has rank less than \(\gamma\) is closed. It is the
intersection of the vanishing loci of the corresponding augmented minors,
and is projective. It is preserved by the connected solvable product group
of Section 3. If nonempty, the Borel fixed-point theorem would produce an
invariant plane. Sections 3--6 exclude every such plane. Hence the bad
locus is empty, proving Theorem 1.

The fixed-point theorem used here is the same one as in the frozen proof:
Milne, *Algebraic Groups*, corrected 2022 text, Corollary 17.3,
<https://www.jmilne.org/math/Books/iAG2022.pdf>.

For any subspace \(S\) of dimension at least \(\gamma\), restrict to a
\(\gamma\)-plane in it; for a smaller subspace, extend it to such a plane.
The core dimensions here are much larger than \(\gamma\), so this
extension is available. This proves the last assertion of Theorem 1.

## 8. Why the star-core deficit can be removed

It is not necessary to keep the final mixed tuple on the star locus. Let
\(\mathcal M\) be the irreducible parameter space of unrestricted actual
mixed tuples, and let \(E=A^*\otimes B^*\otimes C^*\) be fixed. The full
core conormal is \(K_\mu=\ker C_\mu\), where the actual core-tangent
constraint matrix \(C_\mu\) depends polynomially on the mixed factors.
The relative incidence

\[
\mathcal G=\{(\mu,V)\in\mathcal M\times\operatorname{Gr}(\gamma,E):
V\subset K_\mu\}
\tag{19}
\]

is closed, and its projection to \(\mathcal M\) is proper. This remains
true even where \(\dim K_\mu\) jumps.

Fix any pure head block \(p\) from Theorem 1. Its radial equations have a
fixed nonzero elimination minor depending only on its pure factors. On
this fixed chart the homogeneous mixed matrix and the inhomogeneous map
on core forms are polynomial in \(\mu\), up to fixed nonzero constants.
The conditions

\[
\operatorname{rank}H_{p,\mu}=a,\qquad
\operatorname{rank}[H_{p,\mu},Q_{p,\mu}|_V]=a+\gamma
\tag{20}
\]

therefore define an open subset of \(\mathcal G\). They can equivalently
be expressed directly by original augmented minors.

At the special star tuple \(\mu_*\), these opens, as \(p\) varies, cover
the projective fiber \(\operatorname{Gr}(\gamma,K_*)\). A finite subcover
\(p_1,\ldots,p_L\) exists. The complement of their union is closed in
\(\mathcal G\), so its proper projection is closed in \(\mathcal M\)
and does not contain \(\mu_*\). On the complementary nonempty open,
every \(\gamma\)-plane in every \(K_\mu\) has a detector. This proves the
openness assertion of Theorem 2 without assuming constant core rank.

The expected core-rank open is nonempty. Indeed \(k\le a\) and
\(k-1\le(s-1)^2\). Normalize independent mixed first factors to
\(e_1,\ldots,e_k\). For a slice indexed by \(i\le k\), its own B/C
tangent has dimension \(2s-1\). Modulo it, the other \(k-1\) rank-one
products are generically independent in a space of dimension
\((s-1)^2\). For each fixed \(i\), this follows by freely choosing those
other products to map to independent basis products of the quotient; the
finitely many resulting nonempty rank opens intersect. In an inactive
slice, the \(k\) products are generically independent in \(B\otimes C\).
Thus the total core tangent dimension is

\[
k(2s-1+k-1)+(a-k)k=k(a+2s-2),
\]

as claimed in (2). This open intersects the universal-detector open in the
irreducible space \(\mathcal M\).

There is no small-core exception here: since \(k\le s\),

\[
Z\ge as^2-s(a+2s-2)=s(2s-1)(s-1)>\gamma.
\]

Consequently the extension argument for subspaces of dimension below
\(\gamma\) also applies on the expected-rank open.

For comparison only, at the original star tuple the tangent rank is
\(a+2\rho k\), and the conormal dimension is
\(K_*=as^2-a-2\rho k\). Its excess over (2) is \(a(k-1)\). The properness
argument explains why this excess need not be paid by the final stacked
construction: the universal detector property persists after the mixed
tuple leaves the star locus.

## 9. Stacking, original-parent scope, and limits

Choose a tuple in both opens of Section 8. Successively apply its universal
detector property to the current residual core kernel. Each head removes
\(\min(\gamma,\dim S)\) dimensions. Conversely a head has only
\(\gamma\) residual rows, so the generic residual kernel dimension is
exactly \([Z-\gamma q]_+\). Finitely many choices exhibit a nonzero
original stack minor. Its open intersects the unchanged original
cross-head reconstruction opens on the same irreducible actual-factor
parameter space.

If \(m=s+2q\) and \(r=aq+k\), the exact arithmetic identity is

\[
\gamma q-Z=r(a+2m-2)-am^2.
\tag{21}
\]

Thus whenever this \(r\) is the critical count
\(\lceil am^2/(a+2m-2)\rceil\), Theorem 2 supplies full span for that
original parent format, using the pinned reconstruction theorem. Formula
(21) has the expected core \(Z\), not the larger star core \(K_*\).

The theorem in this note is stated only for (1). It is not by itself a
statement for every critical remainder \(k\), every parity of \(m\), or
every small odd \(a<49\). Ordinary lower-surplus detector results and the
one-overflow extension must be applied with their own hypotheses when the
critical remainder changes. No formal proof assistant verification is
claimed. The original Friedland problem is concluded only in the ranges
where all these hypotheses and the original-parent reconstruction and
arithmetic have separately been checked.
<!-- END COMPONENT: geometry/FULL_GAMMA_STAR_CORE.md -->

---

## Component 6: geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md

SHA256 `89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6`.

<!-- BEGIN COMPONENT: geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md -->
# The one-overflow remainder and the complete lower-surplus range

2026-12-08. This is a separate extension of the now-frozen
`FULL_GAMMA_STAR_CORE.md`; it does not change that note's statement or proof.
All factors and equations have their original meanings. The actual radial
overflow source is Git blob `02fe959a108b774e65d0322438464e2f3eaacc64`,
and the ordinary detector source is Git blob
`52fb2523512efc953fce06af485ef3be0426ccae`, both recorded in
`continuation/SOURCE_MANIFEST.json`.

## 1. The remaining congruence class

Let

\[
a=2s+1\equiv7\pmod8,\qquad a\ge15,\qquad
\rho=s-1,\qquad \gamma=s-2,\qquad k=(3s-1)/4.
\tag{1}
\]

Thus \(4k-a=\gamma\). The core width is \(h=s\), and the mixed long
factors initially equal the same stars as in the full-surplus proof.
There are \(k\) independent mixed first factors.

**Proposition.** Every \(\gamma\)-plane in the actual star-core conormal
admits an injective actual residual detector. The property persists on a
nonempty open of unrestricted mixed tuples and may be imposed together
with expected core rank \(k(a+2s-2)\).

The only new case compared with the ordinary cutoff is a projected Ferrers
diagram with \(\gamma=s-2\) cells. It has only one interpolation overflow.

## 2. Reduction to the one-index first-overflow plane

Use the Borel group fixing the actual mixed first span pointwise, as in
Section 3 of `FULL_GAMMA_STAR_CORE.md`. Its first complement has dimension
\(a-k\ge\gamma\). A fixed \(\gamma\)-plane therefore has its first
covectors in the annihilator of the mixed span. A star-direction cell in
either long factor would force \(\rho+1=s>\gamma\) cells by lower
closure, so every fixed plane is reserved-only.

For a \(\gamma\)-cell lower ideal \(I\), let \(J\) be its long-factor
projection and let \(n=|J|\). If \(n\le s-3\), the pinned ordinary
group/scaling argument has its exact degree hypothesis \(s\ge n+3\)
and supplies all \(\gamma\) detector rows. Its group-capacity condition
\(5\gamma\le3a\) and the first-annihilator dimension bound both hold.

If \(n=\gamma=s-2\), every first index is zero. For Ferrers row lengths
\(\lambda_b\), set \(e_b=\sum_{v<b}\lambda_v\), assign Y powers
\(s+1+e_b\), and assign Z powers \(4+l\) to its columns. These powers fit
the actual inherited tail lists: both used offsets are at most \(s-3\).
The product degrees run once through

\[
s+3,s+4,\ldots,2s=a-1.
\]

All formal scalar coefficients are positive. After rescaling the normal
columns, the actual response space at the roots of \(Q_a(T)=T^a+T-1\)
is

\[
F=\left\langle T^s,T^{s+1},\ldots,T^{a-5},
\ dT^{a-4}-T^{-3}\right\rangle,
\qquad d=c-1,
\tag{2}
\]

where \(c\) is the actual positive first-overflow coefficient. The value
\(d=c-1\) uses that \(s\equiv3\pmod4\) is odd. This is the exact
first-overflow formula, not a formal high-degree substitution.

Multiplying by \(T^3\) gives the independent polynomials

\[
T^{s+3},\ldots,T^{a-2},\quad dT^{a-1}-1.
\]

They have degree less than \(a\), so their node evaluations are independent,
including when \(d=0\). Thus \(\dim F=s-2=\gamma\).

## 3. An infinite range from projective incidence

Take \(\alpha_0=\mathbf1\), \(U=\langle\mathbf1\rangle\), and choose
the \(k\) rows of \(X\) in \(U^\perp\). The actual augmented equations
are

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0,
\qquad P\in F.
\tag{3}
\]

The rank-stratum argument of Section 5 of `FULL_GAMMA_STAR_CORE.md`, now
with \(\ell=1\), has bounds

\[
\begin{array}{c|c}
\text{rank modulo }U & \text{projective dimension bound}\\\hline
4&a+\gamma-1\\
2\text{ or }3&\gamma+7\\
1&5\\
0&\text{empty}.
\end{array}
\]

The last assertion uses that \(1,T,T^2\) are independent node-evaluation
vectors, so \(U\cap DU=U\cap D^2U=0\). Write \(s=4u+3\); then
\(\gamma=4u+1\), \(k=3u+2\), and

\[
2k-\gamma=2u+3.
\]

For \(u\ge3\), equivalently \(a\ge31\),
\(\gamma+7<2k\) and \(5<k\). Every stratum has dimension strictly less
than the number of conditions it imposes on the ordered rows of \(X\).
Therefore generic \(X\) makes (3) injective. The full augmented rank
\(a+\gamma=4k\) also forces \(\operatorname{rank}X=k\).

This is an arbitrary-dimensional proof for the whole infinite progression
\(a\equiv7\pmod8\), \(a\ge31\).

## 4. Exact bases at a=15 and a=23

The script `verify_one_overflow_bases.py` supplies the two smaller dimensions
outside that incidence estimate. It uses integer nodes \(1,\ldots,a\)
and the exact general-node overflow formula from the pinned source, including
all elementary-symmetric corrections. For each dimension it checks every
integer coefficient

\[
1\le c\le\lceil s/2\rceil.
\]

This is a superset of all possible positive coefficients of the final cell
of any of the Ferrers assignments above. All normal columns are rescaled
by their individual nonzero coefficients. The first covector is exactly
\(\mathbf1\), and every row of \(X\) annihilates it.

The run produced ten nonzero \((a+\gamma)\)-square minors, with no retries.
The exact residues, deterministic seeds, minor row indices, and matrix hashes
are in `ONE_OVERFLOW_BASE_CERTIFICATES.json`. The matrices have homogeneous
rank \(a\) and augmented rank \(a+\gamma\).

These are characteristic-zero certificates. Keep the sampled first
\(a-1\) coordinates of each row as integers and set the last coordinate to
minus their integer sum. Evaluate the same exact rational overflow formulas
at the same integer nodes. Their denominators are powers of the nonzero
nodes, all invertible modulo \(1000003\). The nonzero modular determinant
therefore proves a nonzero rational determinant.

All possible fixed ideals are now detected for (1). Independent mixed
first factors and selected annihilator covectors can be transported to the
same fixed ordered tuple. The Borel argument proves the star-core assertion;
the proper relative-Grassmannian argument in Section 8 of
`FULL_GAMMA_STAR_CORE.md` proves its unrestricted mixed deformation. Expected
core rank is available because \(k\le a\) and \(k-1\le(s-1)^2\).

## 5. Consequence: every lower positive surplus at a>=49

For arbitrary odd \(a=2s+1\ge49\), set

\[
G=s-1+(s\bmod4).
\]

For **every** positive integer \(\gamma\) satisfying

\[
\gamma\le G,\qquad a+\gamma\equiv0\pmod4,
\tag{4}
\]

the \(\nu=1\), \(h=s\), \(k=(a+\gamma)/4\) actual head family has the
universal full-\(\gamma\) detector property on a nonempty open of
unrestricted mixed tuples. It can be combined with expected core rank and
the original reconstruction opens.

To check that these cases are exhaustive, write \(j=s\bmod4\). The maximum
\(\gamma=G\) is Theorems 1--2 of `FULL_GAMMA_STAR_CORE.md`. The next allowed
value is \(G-4=s+j-5\). For \(j=0,1,2\), this is already at most
\(s-3\), so every lower value is in the pinned ordinary range. For \(j=3\)
the next value is \(s-2\), exactly Proposition (1); every value below it
is at most \(s-6\), again ordinary. No intermediate remainder has been
skipped.

Thus for (4), with
\(Z=as^2-k(a+2s-2)\), \(m=s+2q\), and \(r=aq+k\), the resulting residual
kernel has dimension \([Z-\gamma q]_+\), and

\[
\gamma q-Z=r(a+2m-2)-am^2.
\]

Full span follows whenever this \(r\) is the original critical count.
This remains a statement with the displayed width parity \(m\equiv s\pmod2\)
and the actual remainder range (4); conclusions for the other parity or a
claimed width threshold require the separate parent arithmetic and the
corresponding detector family.
<!-- END COMPONENT: geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md -->

---

## Component 7: bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md

SHA256 `5a05b62b4585bb728d43ea3e2e53a926a70176f0a14455073102a1aab5f8db61`.

<!-- BEGIN COMPONENT: bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md -->
# Maximal-surplus parity tail and a both-parity quadratic tail

2026-12-08 JST. This is a separate corollary of the now-frozen new detector
theorems. It leaves the old-input proof
`UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` unchanged. All span
claims refer to the original tangent map over \(\mathbb C\) at exactly
the critical number of actual rank-one tensor points.

## 1. Frozen dependencies and definitions

The following current-round sources were read and pinned by SHA-256:

| Source | SHA-256 |
|---|---|
| `../geometry/FULL_GAMMA_STAR_CORE.md` | `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286` |
| `../geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md` | `89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6` |
| `../root/OPENNESS_TRANSFER.md` | `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24` |
| `UNRESTRICTED_DEFORMATION_AND_LINEAR_ERROR_TAIL.md` | `7c6a7d91231a9c634e399558c1f2f482e0359a0d3510ce9bbcdff34b8e204310` |

The old \(\nu=3\) detector is
`sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Section 5, Git blob
`52fb2523512efc953fce06af485ef3be0426ccae`. The exact width-one border is
`sources/EXACT_BORDERS.md`, Git blob
`90486327b5579ad4a636ad67c55373fa6623e8bb`.

Let

\[
a=2s+1\ge49\text{ be odd},\qquad j=s\bmod4\in\{0,1,2,3\},
\qquad C=a(a-2)^2,
\]

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\tag{1}
\]

For \(m=s+2q\), put \(k=R_a(m)-aq\) and
\(\gamma=4k-a\). The exact critical identities are

\[
\gamma(a+2m-2)-C=4\sigma,
\quad\sigma=R_a(m)(a+2m-2)-am^2,
\quad0\le\sigma<a+2m-2.
\tag{2}
\]

Hence \(\gamma\) is the smallest positive integer in the residue
\(-a\pmod4\) at least \(C/(a+2m-2)\). It decreases, possibly by
carries, as \(m\) increases through this parity.

## 2. Every lower remainder is included

Set

\[
\boxed{G_{\max}=s-1+j.}
\tag{3}
\]

The full maximal-star theorem proves the universal actual detector at
\(\gamma=G_{\max}\). The next positive allowed surplus is
\(G_{\max}-4=s+j-5\). For \(j=0,1,2\) this is at most \(s-3\),
so every lower surplus is in the old ordinary range. For \(j=3\) it is
\(s-2\), covered by the separate one-overflow theorem; the following
surplus is \(s-6\) and all further ones are ordinary. Therefore for
every positive

\[
\gamma\le G_{\max},\qquad \gamma\equiv-a\pmod4,
\tag{4}
\]

the full \(\gamma\)-row universal detector persists on a nonempty
open of unrestricted mixed tuples.

For every such \(\gamma\), \(k=(a+\gamma)/4\le s\), since
\(k\le(3s+j)/4\le s\). Thus
\(k\le a\) and \(k-1\le(s-1)^2\). The expected-core open exists,
and its dimension is

\[
Z(\gamma)=as^2-\frac{a+\gamma}{4}(a+2s-2).
\tag{5}
\]

There is no vacuous small-kernel exception to the plane-extension argument:

\[
Z(\gamma)\ge s(2s-1)(s-1)>(s+2)s^2\ge\gamma s^2
\tag{6}
\]

for \(s\ge24\). The strict middle inequality is equivalent to
\(s^2-5s+1>0\). In particular \(Z(\gamma)>\gamma\).
The transferred full detector open meets this expected-core open.
The original cross-head reconstruction then yields span whenever
\(\gamma q\ge Z(\gamma)\).

## 3. Exact maximal-surplus tail for one parity

Define

\[
\boxed{M_{\max}=s+2\left\lceil
\frac{Z(G_{\max})}{G_{\max}}\right\rceil.}
\tag{7}
\]

**Theorem 1.** For every integer \(m\ge M_{\max}\) with
\(m\equiv s\pmod2\), the original tangent map spans at exactly
\(R_a(m)\) points.

Indeed \(4Z(\gamma)=C-\gamma(2a-3)\), and at (7) the slack is
\(G_{\max}\lceil Z(G_{\max})/G_{\max}\rceil-Z(G_{\max})\), between
zero and \(G_{\max}-1\). The count is exactly critical because its
denominator exceeds \(G_{\max}\). At every later width, the critical
surplus is positive and at most \(G_{\max}\). Section 2 supplies the
actual theorem for that width's own remainder, and

\[
\gamma q-Z(\gamma)=\sigma\ge0
\tag{8}
\]

proves full span. This checks all carries rather than retaining the same
\(k\) past its valid interval.

Equivalently, (7) is the least integer of parity \(s\) at least

\[
T(G_{\max})=\frac{C}{2G_{\max}}-\frac{a-2}{2}.
\tag{9}
\]

The four exact real thresholds before parity rounding are:

| \(j\) | \(T(G_{\max})\) |
|---:|---|
|0|\(a^2-3a/2+2+3/(a-3)\)|
|1|\(a^2-7a/2+2+1/(a-1)\)|
|2|\(a^2-11a/2+10-9/(a+1)\)|
|3|\(a^2-15a/2+26-75/(a+3)\)|

The rounding adds less than two. In particular the maximal-surplus parity
tail begins below \(a^2\) throughout the stated \(a\ge49\) range.
This is a result for one width parity, not yet a both-parity conclusion.

## 4. A both-parity tail using the inherited exact width-one border

Let \(G_3\) be the largest positive integer at most \(s-3\) with
\(G_3\equiv a\pmod4\), and put

\[
\boxed{G_*=G_3+2.}
\tag{10}
\]

Explicitly:

| \(j\) | \(G_3\) | \(G_*\) | Source for the top \(\nu=1\) level |
|---:|---:|---:|---|
|0|\(s-3\)|\(s-1\)|new maximal-star theorem|
|1|\(s-6\)|\(s-4\)|old ordinary detector|
|2|\(s-5\)|\(s-3\)|old ordinary detector|
|3|\(s-4\)|\(s-2\)|new one-overflow theorem|

All lower positive \(\nu=1\) levels are included by Section 2.
Define

\[
\boxed{M_*=s+2\left\lceil\frac{Z(G_*)}{G_*}\right\rceil.}
\tag{11}
\]

**Theorem 2.** For every integer \(m\ge M_*\), of either parity,
the original tangent map spans at exactly \(R_a(m)\) actual points.

The \(\nu=1\) parity follows from Section 3 with cap \(G_*\).
For the other parity, take a target \(m\ge M_*\), and let
\(u=m-1\), \(D_u=a+2u-2\). Its predecessor has the \(\nu=1\)
parity and is at least \(M_*\).

Since \(G_*\le s-1<a/2\), inequality (11) in the old-input note gives
\(q>s^2\) at the start and at all later source widths. Therefore
\(D_u>a^2-2\), and

\[
\frac{a(u+1)^2}{D_u+2}-\frac{au^2}{D_u}
=\frac a2-\frac{C}{2D_u(D_u+2)}\in(s,s+1).
\tag{12}
\]

Thus the critical increment is \(s\) or \(s+1\), and the target
surplus differs from its predecessor's by \(-2\) or \(+2\),
respectively.

If the target surplus is at most \(G_3\), the old \(\nu=3\) full
detector, unrestricted deformation, and expected-core calculation prove
it directly. Otherwise the target surplus is at least \(G_3+4=G_*+2\).
Its predecessor's surplus is at most \(G_*\), so (12) forces equality:
the source surplus is \(G_*\), the target surplus is \(G_*+2\),
and the critical increment is \(s+1\).

The inherited exact border criterion for \(l=s+1\) requires
\(2R_a(u)\ge s(2u-s)\). Writing \(u=s+2q\),
\(R_a(u)=aq+k\), its exact excess is

\[
2R_a(u)-s(2u-s)=2q+2k-s^2>0.
\tag{13}
\]

The border is therefore valid at precisely the required critical count.
It glues to the already proved source span on the common actual-factor
rank opens. This proves Theorem 2, including the width-one carry cases.
No inference from \(R_a(m)+1\) points is involved.

## 5. Explicit uniform bound and arithmetic controls

Equation (11) is the least integer of parity \(s\) at least
\(T(G_*)\), with rounding less than two. From
\(G_*\ge(a-9)/2\),

\[
\begin{aligned}
M_*&<\frac{a(a-2)^2}{a-9}-\frac{a-2}{2}+2\\
&=a^2+\frac92a+52+\frac{441}{a-9}\\
&<a^2+\frac92a+64\qquad(a\ge49).
\end{aligned}
\tag{14}
\]

Consequently the following simple both-parity bound holds:

\[
\boxed{a\ge49\text{ odd},\quad
m\ge\left\lceil a^2+\frac92a+64\right\rceil
\ \Longrightarrow\ \operatorname{Spans}(a,m,m,R_a(m)).}
\tag{15}
\]

The exact threshold (11) is usually smaller than (15).

`check_maximal_surplus_corollary.py` separately replays the maximal caps,
their complete lower-remainder classification, critical endpoints and
carries, the four real threshold expansions, the joint parity/border
cases, and (14), using exact integer or rational arithmetic. Its results
are in `MAXIMAL_SURPLUS_CHECKS.json`. These are arithmetic controls for
the displayed proof; the current geometric determinant and incidence
proofs remain the sources for the infinite detector statements.

The theorem does not cover every width \(m\ge a\), does not claim a
new literature priority result, and has not been translated into a
geometric Lean kernel proof. Earlier closed small dimensions remain
separate inherited results.
<!-- END COMPONENT: bands/MAXIMAL_SURPLUS_TAIL_COROLLARY.md -->

---

## Component 8: mixed/ACTUAL_MIXED_RELATIVE_POSITION.md

SHA256 `4301ee5ff2b125f1be2d3173dede0f32d245dbfaeda20e0b6aeb284b9c55e18e`.

<!-- BEGIN COMPONENT: mixed/ACTUAL_MIXED_RELATIVE_POSITION.md -->
# Actual mixed-arm relative position and a precise failed transfer

2026-12-08 JST. This note addresses the original joint map with shared actual
long-factor pairs. Its statements hold in arbitrary finite dimensions. It
does not assert that the required generic joint rank has now been proved.

## 1. The actual map and its parameter dependencies

Work over \(\mathbb C\). Fix actual pairs \((y_i,z_i)\in B\times C\), a direct
sum \(A=\bigoplus_G A_G\), and each group's own full marked first factors.
Let \(d_G=\dim A_G\), \(b=\dim B\), \(c=\dim C\), and \(L=b+c-2\).

The local conormal \(W_G\) consists of the trilinear forms in
\(A_G^*\otimes B^*\otimes C^*\) annihilating:

1. every first-only arm \(A_G\otimes y_i\otimes z_i\);
2. both long arms at each of group \(G\)'s own full marked points.

These are the original tensor equations, including any dependencies among the
marked \(y_i\)'s or \(z_i\)'s. We work on an open set where
\(\delta_G=\dim W_G\) is constant. At a mixed mark \(j\), put

\[
H_j=(B/\langle y_j\rangle)^*\oplus(C/\langle z_j\rangle)^*.
\]

For an actual first-factor component \(x\in A_G\), define

\[
M_{j,G}(x):W_G\longrightarrow H_j,\qquad
F\longmapsto \bigl(F(x,-,z_j),F(x,y_j,-)\bigr).
\tag{1}
\]

The first-only equations make (1) well defined. Its dependence on \(x\) is
linear, while its matrix entries inherit the same shared \((y_i,z_i)\) and
the equations defining \(W_G\). They are not independent indeterminates.

For \(k\) mixed marks, the remaining problem is injectivity of

\[
\Phi_{\mathbf x}:\bigoplus_G W_G\longrightarrow\bigoplus_{j=1}^k H_j,
\qquad
(F_G)_G\longmapsto
\left(\sum_G M_{j,G}(x_j^G)F_G\right)_j.
\tag{2}
\]

The previous promotion argument proves generic individual injectivity in its
stated local ranges, simultaneously on a common actual-factor open. Neither
that fact nor \(\sum_G\delta_G\le kL\) proves injectivity of (2).

## 2. Exact exterior-coefficient criterion

This criterion retains all dependencies in (1). It does not require an image
family to dominate a Grassmannian.

For each \(G\), put \(H=\bigoplus_jH_j\), and write

\[
N_G(\mathbf x_G):W_G\longrightarrow H,\qquad
N_G(\mathbf x_G)F=(M_{j,G}(x_j^G)F)_j.
\]

Choose a basis \(w_{G,1},\ldots,w_{G,\delta_G}\) of \(W_G\), and form the
homogeneous vector-valued polynomial

\[
\omega_G(\mathbf x_G)=
N_G(\mathbf x_G)w_{G,1}\wedge\cdots\wedge
N_G(\mathbf x_G)w_{G,\delta_G}
\in \bigwedge^{\delta_G}H.
\tag{3}
\]

For \(\delta_G=0\), set \(\omega_G=1\). Let \(C_G\) be the linear span of the
coefficient vectors of (3).

**Proposition 1.** There exists a tuple of actual mixed first factors for
which (2) is injective if and only if the wedge product map

\[
\bigotimes_G C_G\longrightarrow
\bigwedge^{\sum_G\delta_G}H
\tag{4}
\]

is nonzero.

**Proof.** The top exterior power of (2) is
\(\bigwedge_G\omega_G(\mathbf x_G)\). The variables \(\mathbf x_G\) belonging
to different groups are disjoint. Therefore its coefficients are exactly
the wedge products of one coefficient vector from each \(\omega_G\),
without cancellation between different tuples of monomials. It is a
nonzero polynomial precisely when (4) is nonzero. A nonzero polynomial over
\(\mathbb C\) is nonzero somewhere and on a nonempty Zariski open. Its
nonvanishing is precisely injectivity of (2). \(\square\)

Changing a basis of \(W_G\) multiplies (3) by a nonzero scalar, so the test is
intrinsic. The coefficient span also equals the span of all values of
\(\omega_G\): a linear functional annihilates all values exactly when it
annihilates every polynomial coefficient.

For one mixed mark, the number of possible monomial coefficients is

\[
\dim C_G\le {d_G+\delta_G-1\choose \delta_G}.
\tag{5}
\]

For a pair group this is at most \(\delta_G+1\), regardless of the dimension
of the target Grassmannian. For a quadruple it is at most
\({\delta_G+3\choose3}\). The image may therefore be highly constrained while
still satisfying (4).

The criterion applies over the rational function field of the common actual
long-factor coordinates and own marked first factors, on any constant-rank
chart for the \(W_G\)'s. Thus it is also an exact generic criterion. It does
**not** assert nonvanishing of (4) for the Friedland residuals; that is a
remaining mathematical obligation.

## 3. A pair-group criterion using its actual matrix pencil

Suppose there is one mixed mark and one pair group. Fix actual mixed
components for all other groups. Assume their sum map is injective, with
image \(U\subset H\). Write \(D=\dim W_2>0\), choose a basis \(e_0,e_1\)
of \(A_2\), and let

\[
P_0=\pi_U M_2(e_0),\qquad
P_1=\pi_U M_2(e_1):
W_2\longrightarrow Q=H/U.
\]

The pair component \(x=e_0+\lambda e_1\) gives the actual pencil

\[
P(\lambda)=P_0+\lambda P_1.
\tag{6}
\]

**Proposition 2.** The following conditions are equivalent:

1. for some actual pair component \(x\), its image is disjoint from \(U\)
   and \(M_2(x)\) is injective;
2. \(P(\lambda)\) has column rank \(D\) over \(\mathbb C(\lambda)\);
3. the following coefficient map is injective:

\[
\begin{aligned}
T_D: W_2^{\oplus D}&\longrightarrow Q^{\oplus(D+1)},\\
(v_0,\ldots,v_{D-1})&\longmapsto
(P_0v_0,\ P_0v_1+P_1v_0,\ldots,
P_0v_{D-1}+P_1v_{D-2},\ P_1v_{D-1}).
\end{aligned}
\tag{7}
\]

**Proof.** A nonzero full minor of the homogeneous pencil is nonzero on a
nonempty open of \(\mathbf P^1\), and hence at a finite \(\lambda\).
This proves equivalence of 1 and 2.

The kernel of (7) is the space of polynomial vectors

\[
v(\lambda)=v_0+\lambda v_1+\cdots+\lambda^{D-1}v_{D-1}
\]

such that \(P(\lambda)v(\lambda)=0\). Thus 2 implies 3.

Conversely suppose the normal rank is \(\rho<D\). If \(\rho=0\), any
nonzero constant vector gives a kernel element. Otherwise choose \(\rho\)
independent columns and \(\rho\) rows giving a nonzero determinant
\(\Delta(\lambda)\). Add a further column. Cramer's rule gives a relation
whose coefficient on this further column is \(\Delta\), and whose other
coefficients are signed \(\rho\times\rho\) minors. The relation holds on the
selected rows and, by normal rank \(\rho\), on every row over
\(\mathbb C(\lambda)\). All coefficients are polynomials of degree at most
\(\rho\le D-1\), and \(\Delta\ne0\). Hence (7) has nonzero kernel. \(\square\)

This is an elementary polynomial-kernel formulation of a standard matrix
pencil test; no novelty claim is made for the linear algebra.

### Avoiding any arbitrary choice of quotient coordinates

Let \(R:V\hookrightarrow H\) be the actual injective sum map of the other
groups, so \(U=\operatorname{im}R\). Formula (7) is equivalently the full
column rank of the actual block map

\[
\begin{aligned}
\widetilde T_D:
W_2^{\oplus D}\oplus V^{\oplus(D+1)}
&\longrightarrow H^{\oplus(D+1)},\\
(\mathbf v,\mathbf u)&\longmapsto
\bigl(M_2(e_0)v_0-Ru_0,\\
&\quad M_2(e_0)v_1+M_2(e_1)v_0-Ru_1,\ldots,\\
&\quad M_2(e_1)v_{D-1}-Ru_D\bigr).
\end{aligned}
\tag{8}
\]

Indeed projection modulo \(U\) maps its kernel to \(\ker T_D\), and every
element of \(\ker T_D\) has unique lifts \(u_i\), since \(R\) is injective.
This gives an isomorphism of kernels. The same entries of the original
matrices recur in the blocks of (8); those repeats are essential.

For generic own factors and common pairs, the other mixed components may
also be treated as independent rational parameters. Consequently (7) or (8)
is an exact criterion for the existence of a generic joint witness, not a
criterion restricted to independently moving target planes.

### The existing \(4+3+2\) stress family

For the already recorded family \(a=9\), even \(m\ge70\), the floor
allocation has one mixed mark and

\[
\delta_4=46,\qquad \delta_3=0,\qquad D=\delta_2=m+22,\qquad L=2m-2.
\]

Fix an actual quadruple component with injective image \(U\). Then

\[
\dim Q=L-46=2m-48,\qquad
\dim Q-D=m-70\ge0.
\]

Although neither image family dominates its full Grassmannian with common
long factors fixed, the desired relative rank is precisely full column rank
of (7) for these **actual** matrices. The upper bound on a polynomial
failure certificate is \(D-1=m+21\).

This identifies a definite missing theorem: prove the actual generic
injectivity of (7), or equivalently prove (4) is nonzero. No such uniform
nonvanishing is proved here. The \(a=9\) original family already has prior
all-width results; this reformulation does not create new case coverage.

### Why a bounded-degree search needs an additional geometric theorem

The degree \(D-1\) in Proposition 2 cannot be replaced by an absolute
constant from pencil size and individual injectivity alone. For arbitrary
\(D\), put \(H=\mathbb C^{D+1}\) with basis
\(u,e_0,\ldots,e_{D-1}\), \(U=\langle u\rangle\), and define

\[
M(\lambda)v=v_{D-1}u+
\sum_{j=0}^{D-2}(v_j-\lambda v_{j+1})e_j.
\]

This is injective at every finite \(\lambda\): the \(u\) coordinate first
gives \(v_{D-1}=0\), and the recurrence gives every other coordinate zero.
The inclusion \(U\hookrightarrow H\) is also injective, and the combined
domain has dimension \(D+1=\dim H\). Nevertheless, their images meet in
\(U\), because

\[
M(\lambda)(\lambda^{D-1},\lambda^{D-2},\ldots,1)=u.
\]

Modulo \(U\), every polynomial kernel vector is a polynomial multiple of
the displayed vector. Its smallest possible degree is therefore \(D-1\).
Tests truncated at degree \(D-2\) would incorrectly certify absence of a
polynomial kernel. The example is an abstract matrix pencil, not a claim
that these spaces are realized by the full Friedland marked constraints.
It proves that a uniform shorter truncation must use additional properties
of those actual constraints. The negative controls in the verifier test
exactly this recurrence and its shortest degree.

## 4. Why a tempting bilinear-transfer argument cannot work

The previous bilinear-nonannihilation-gale proof uses a strong condition:
for every nonzero source residual \(F\) and nonzero receiver covector
\(\lambda\), some independently variable scalar coefficient has a nonzero
bilinear pairing. A maximum-rank derivative argument then excludes a
nonzero right kernel and left kernel simultaneously.

For the actual mixed map of one group, the analogous bilinear map is

\[
\beta_G:W_G\times H_j^*\longrightarrow A_G^*,\qquad
\beta_G(F,\lambda)(v)=\lambda(M_{j,G}(v)F).
\tag{9}
\]

**Proposition 3.** If \(W_G\ne0\) and \(L>d_G\), it is impossible to have

\[
\beta_G(F,\lambda)\ne0
\quad\text{for every }F\ne0,\lambda\ne0.
\tag{10}
\]

**Proof.** Fix any nonzero \(F\). The span of all \(M_{j,G}(v)F\), as
\(v\) ranges over \(A_G\), has dimension at most \(d_G\), because the map is
linear in \(v\). Since \(L>d_G\), that span has a nonzero annihilator
\(\lambda\in H_j^*\). For this pair, \(\beta_G(F,\lambda)=0\). \(\square\)

This obstruction holds for every actual pair tuple and every local
conormal; no genericity assumption is involved. In particular the naive
transfer fails for pair, triple and quadruple groups when \(2m-2>d_G\).

More generally, if a bilinear map
\(R\times\Lambda\to\mathbb C^d\), with
\(\dim R=u>0\), \(\dim\Lambda=v>0\), has no nonzero zero pair, then

\[
d\ge u+v-1.
\tag{11}
\]

Indeed the \(d\) scalar bilinear equations define hyperplane sections of the
Segre variety \(\mathbf P(R)\times\mathbf P(\Lambda)\), whose dimension is
\(u+v-2\). A linear subspace of codimension at most this dimension meets the
Segre variety over \(\mathbb C\), by the projective dimension theorem.
Thus an empty zero locus requires at least \(u+v-1\) equations.

One can apply the first, elementary argument even to the combined
first-factor variations of every group at a fixed mixed mark: for any fixed
global residual tuple their span in \(H_j\) has dimension at most
\(\sum_Gd_G=a\). In the sorted square range \(m\ge a\ge3\),

\[
L=2m-2>a.
\]

Thus universal nonannihilation on the entire ambient left space cannot be
obtained by those variations alone.

### What this obstruction does and does not say

At a maximum-rank parameter, derivatives are paired only with the
**actual right and left kernels**, which may be much smaller and correlated
with the current matrices. Proposition 3 does not produce a left-kernel
vector for the joint map. Its annihilating covector may be unrelated to the
joint cokernel. Therefore it does not prove rank defect, even at a single
actual configuration.

The prior Gale proof remains valid: it uses specially reduced source and
receiver spaces and many genuinely independent coefficients. It never
asserts (10) for the present entire \(W_G\) and \(H_j^*\). A valid mixed-arm
proof may use a kernel-restricted incidence argument, variations of common
long factors, higher-order perturbations, or the exact criteria above.

## 5. Verification and remaining scope

The script verify_mixed_audit.py reconstructs local conormals directly from
literal rank-one equations for the dependent-column configuration

\[
(a,b,c;r)=(9,14,14;51),\qquad
(t_4,t_3,t_2)=(22,17,11),
\]

with one common mixed mark. Both the quadruple and triple own marked long
columns are dependent. It checks local dimensions \((8,0,4)\), checks the
actual joint map, and checks the block map (8) using the same matrices. The
fixture checks the formulation and coefficient ordering; it is not an
extrapolation to arbitrary \(m\), and it adds no new original case.

The independent chart audit and two-prime targeted chart replays are in
CHART_AUDIT.md. The prior rank-one-generated jet/Rado criterion was also
read; its hypothesis does not say these arbitrary mixed pencil coefficient
matrices are rank-one generated. No such hypothesis is asserted here.

The proved statements here are the exact relative criteria, the bounded
polynomial failure certificate, and the impossibility of the strong
whole-space bilinear transfer. **General actual mixed-arm injectivity
remains open.** These statements are rigorous reformulations or proof-method
barriers, not new Friedland coverage or a counterexample.

## Pinned dependencies

- projective-pencil-image/PROOF.md, blob
  d8ea3d9e3520728d19a7d918fc0fb453c2615ded, audited separately.
- bilinear-nonannihilation-gale/PROOF.md, blob
  da3263ebac48254b12412a25f8be4970da6c0982, source and exact scope of the
  strong condition compared in Section 4.
- dual-jet-matroid/PROOF.md, blob
  ffc4e4bcfa0924d3482922cb85c7faf28b33f180, prior rank-one jet criterion.
- uniform-satellite-overmark/MIXED_NEXT.md, blob
  f5c4918d870163de000d5b57ccc5bfca8cc4dec8, actual mixed map and promotion.
- quadruple-satellite-merging/PROOF.md, blob
  25a939eca6d6d8f61020276bed7ea2bb128b4ba1, exact local quadruple rank and
  the \(4+3+2\) allocation.
- The preceding fixed-common-pair dominance obstruction is retained,
  without modification, as a source copy with its parent publication and
  local hash in the provenance manifest.
<!-- END COMPONENT: mixed/ACTUAL_MIXED_RELATIVE_POSITION.md -->

---

## Component 9: mixed/CHART_AUDIT.md

SHA256 `a6df8a1489c40b86888a33022e858d18a4a19244ccf70898014350f1d94fc75d`.

<!-- BEGIN COMPONENT: mixed/CHART_AUDIT.md -->
# Independent audit of the projective-pencil chart

2026-12-08 JST. Source inspected at repository commit
`042f31c8f89d9b3c4906a3b42063079875451b36`. This is a mathematical and
implementation audit. It does not assert a new solution of the assigned
Friedland parent, which remains open. Exact source copies and their blob and
SHA256 digests are recorded in `SOURCE_PROVENANCE.json`.

## Result and quantifiers

Let \(A,B\) be complex vector spaces with dimensions \(d,k+w\), where

\[
k\ge1,\quad w\ge2,\quad 0<q<d,\quad p=d-q,\quad t=dw-q.
\]

Fix generic actual pairs \((x_i,y_i)\), \(1\le i\le t\), and a generic
evaluation vector \(y_*\). Write \(P=\langle x_i\otimes y_i\rangle\).
On its constant-rank open domain the rational map is

\[
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*),
\qquad
Y\longmapsto\operatorname{ev}_{y_*}(P+A\otimes Y)^\perp.
\]

The new source proves the following **image dimensions for fixed generic
pairs**, rather than only a numerical source/target dimension comparison:

\[
\dim\overline{\operatorname{im}\Psi}
\le\min\{kw,qp,(t-w)(w-1)\};
\]

\[
q=1:\quad \dim\overline{\operatorname{im}\Psi}=\min\{kw,d-1\};
\]

\[
w=2:\quad \dim\overline{\operatorname{im}\Psi}
=\min\{2k,qp,q+2p-2\}.
\]

In particular the width-two chart is dominant precisely when

\[
2k\ge qp\quad\text{and}\quad(p=1\text{ or }q\le2).
\]

I found no gap in the proof of these statements. The following checks identify
the parts on which this conclusion depends.

## Projective upper bound

After quotienting by \(Y\), the \(t\) actual second factors and the evaluation
factor yield \(t+1\) projective points of \(\mathbf P^{w-1}\). Their common
projective coordinate change and their independent rescalings do not alter
the evaluation subspace in \(A^*\). A projective frame uses \(w+1\) points;
the remaining \(t-w\) points have \((t-w)(w-1)\) parameters. The source uses
this only on the generic frame open, which is enough for an image-dimension
bound. The independent bounds \(kw\) and \(qp\) are the dimensions of source
and target. For \(w=2\),

\[
(t-w)(w-1)=q+2p-2,\qquad
qp-(q+2p-2)=(p-1)(q-2).
\]

Thus the obstruction at \(q\ge3,p\ge2\) persists even when the parameter
count \(2k\ge qp\) passes. For example \(d=5,q=3,k=3,w=2\) has image
dimension \(5\), although both Grassmannians have dimension \(6\).

## Differential from actual rank-one equations

Take \(B=Y_0\oplus W\), with \(f_0=y_*\), and a rank-one basis

\[
M_i=x_i\otimes v_i
\]

of the projected codimension-\(q\) space. Lift \(v_i\) by an actual vector
\(a_i\in Y_0\). In the graph chart \(Y=\operatorname{graph}(\epsilon S)\),
the projection is \(v_i-\epsilon Sa_i\). If \(F_\alpha\) is a normalized
annihilator basis, differentiating gives

\[
F'_\alpha(x_i,v_i)=F_\alpha(x_i,Sa_i).
\]

Let \(K_j\) be a basis of the common evaluation kernel in \(A\), and write

\[
K_j\otimes f_0=\sum_i c_{ij}M_i.
\]

The differential coordinate \((\alpha,j)\), up to invertible target chart
coordinates, is therefore

\[
\sum_i c_{ij}F_\alpha(x_i,Sa_i).
\]

This calculation uses the actual equations. It does not replace their entries
by independent parameters. A nonzero differential minor at one actual tuple,
together with the required pivot minors, is a nonzero rational-polynomial
condition on the pair tuple and \(y_*\). Hence it yields the stated generic
fixed-pair conclusion in characteristic zero.

## Attainment in the two exact regimes

For \(q=1\), the retained coordinate products and the replacements

\[
R_i=(e_i+e_0)\otimes(f_{j(i)}-f_0)
\]

are in the claimed annihilator and have distinct selected-cell pivots.
For each special last index of a group, the additional replacement obeys

\[
e_i\otimes f_0
=\frac{(e_i-e_0)\otimes(f_1+f_0)-R_i}{2}+e_0\otimes f_1.
\]

Consequently one common lift direction gives the \(w\) independent linear
forms

\[
f_1^*,\ldots,f_{w-1}^*,\frac{f_1^*-f_0^*}{2}.
\]

Using at most \(k\) such lift directions, and zero lifts on unused roots,
proves rank \(\min(kw,d-1)\), including the nondominant range.

For \(w=2\), each chain has \(L+2\) independent actual products
\(x(z)\otimes(f_0+zf_1)\). Expanding in powers of \(z\) gives disjoint
coefficient supports and a Vandermonde matrix. The differential has the form

\[
\sum_i B_i\bigl((Sa_i)_1-z_i(Sa_i)_0\bigr),
\qquad B_i=U_i c_i.
\]

For \(p=1\), the \(B_i\) span a \(q\)-dimensional space. For
\(q,p\ge2\), the two chains of lengths \(q-1\) and \(1\) give \(q\)
independent diagonal directions. Mixing at two common nonzero nodes in
opposite directions adds two independent off-diagonal directions. At the
first common node the mixed product has a nonzero first-root coefficient and
a second-chain component; at the other the roles are reversed. Thus these
two directions remain independent after quotienting by the diagonal ones.
Each extra constant root contributes two more independent directions,
supported in a new root column, while projection to the old root columns
preserves the old rank. The total is \(q+2p-2\).

The coincident nodes at this construction do not cause a gap: the basis
determinant and the selected \(B_i\)-minor are nonzero there. Allowing each
node to vary inside its prescribed chain combination preserves annihilation.
The resulting nonempty open intersects the distinct-node open. Pairing
independent \(B_i\)'s with distinct nodes and assigning a common lift to each
pair makes their two scalar forms independent. This gives exactly
\(\min(2k,qp,q+2p-2)\).

## Comparison with previous results

The previous dense-normal chart, blob
`25bf7a18662723ce68217d404f7cb1deaf2a7561`, assumed

\[
w-1\ge q,\qquad k(w-1)\ge q(d-q).
\]

Its selected-cell construction and Vandermonde differential are valid; the
new exact formulas strengthen the chart statement in the regimes above.
For \(w=2,q=1\), for example, the old sufficient gate was \(k\ge d-1\),
whereas the exact gate is \(2k\ge d-1\). For \(w=2,q=2\), the previous
dense gate cannot apply at all, while the new gate can.

Neither result supplies a bridge to dependent marked long columns. Their
composition still requires a marked-only floor/ceiling theorem and an
independent marked-column decomposition, in particular \(c\ge t\).

The hyperplane endpoint \(h=d-1\) is **already covered without these chart
gates** by `normal-restriction`, Theorem 3, blob
`23e1d2b01cc3d0f77e35ac6c940292ed0c7a555d`. Under the dictionary
\((a_0,b_0,t_0;p_0,q_0)=(b,c,d;t,E)\), it gives

\[
t=(b-2)(d-1)+1,\qquad c\ge t,
\]

\[
f_d(b,c,t,E)=
\bigl[t(d-1)+(2d+b-3)(c-t)-dE\bigr]_+
\]

for every \(E\ge0\). Its actual hyperplane evaluation and incomplete equality
group argument already control the remainder relative to the free-column
image. The endpoint is not additional coverage of the new chart theorem.

## Implementation audit and deliberately limited replay

In the new verifier, the derivative right-hand side columns are ordered by
\((\alpha,\text{quotient coordinate},\text{lift coordinate})\). The
`reshape(d,w,q,w,k)` matches that order. Contracting the first-factor
coordinate with the evaluation-kernel basis gives the correct target chart.
The code independently reconstructs \(K_j\otimes f_0\) in the rank-one basis
and checks the two differential matrices entry by entry before taking rank.
The \(q=1\) subcritical case first constructs enough lift slots and then
truncates them; it does not index nonexistent slots.

`verify_mixed_audit.py` replays seven targeted chart cases at each of two
primes. These include subcritical \(q=1,w>2\), a single chain, two chains,
and the nondominant \(d=5,q=3,k=3,w=2\) example. It also checks one literal
dependent-column \(4+3+2\) configuration and a relative-pencil coefficient
criterion described separately. The resulting JSON distinguishes these
checks. The source's entire earlier verification suite was **not** rerun,
and its historical counts are not added to this audit's executed counts.

## Scope

The exact chart theorem is validated as an auxiliary statement. Exact image
dimension for \(w\ge3,q\ge2\) is not established. General dependent-column
mixed-arm transversality is not established. No literature-priority claim,
archive-wide independent reproof, original generic-rank coverage increment,
Lean geometry verification, or official acceptance is asserted.
<!-- END COMPONENT: mixed/CHART_AUDIT.md -->
