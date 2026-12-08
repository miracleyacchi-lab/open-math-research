# Actual root lifts and pooling for the projected-normal map

2026-12-08 JST. This is a general paper proof of a projected-normal image-rank
statement, extending the actual chart of
`Friedland/Research/2026-12-08/shared-normal-chart/PROOF.md`.
It does not prove the original Friedland conjecture or the entire assigned
square parent. The geometry below is not yet Lean formalized.

**Main theorem (Section 11).** For every \(p,k\geq1\), \(w\geq2\),
\(q\geq w\) satisfying \(q-\gcd(q,w)\leq w(w-2)\), the generic image
dimension is exactly \(\min(kw,pq)\). In particular, for \(w\geq3\),
this includes every \(w\leq q\leq w(w-2)+1\), all divisible cases
\(q=w\ell\), \(1\leq\ell\leq w-1\), and some further arithmetic cases.
The proof is deterministic and uses one actual common rank-one basis.
Sections 1--10 record simpler constructions that led to it.

## 1. Exact statement

Work over the complex numbers. Let

\[
d=p+q,\quad \dim A=d,\quad \dim B=k+w,\quad
t=dw-q,\qquad p,k\geq1,\quad q\geq w\geq2.
\]

For generic actual ordered rank-one pairs \((x_i,y_i)_{i=1}^t\), set
\(P=\langle x_i\otimes y_i\rangle\). Fix a generic vector \(y_*\in B\).
On the open domain where both the residual dimension and its evaluation
rank are \(q\), consider

\[
\Psi:\operatorname{Gr}(k,B)\dashrightarrow\operatorname{Gr}(q,A^*),
\qquad
Y\longmapsto\operatorname{ev}_{y_*}((P+A\otimes Y)^\perp).
\]

Write \(I\) for the dimension of its image closure for generic fixed
pairs and \(y_*\). Then

\[
\boxed{I\geq w\min(p,k).}\tag{1}
\]

Two exact consequences follow from the source and target dimension bounds:

* If \(q=w\), then for all \(p,k\geq1\),
  \(I=\min(kw,pq)=w\min(k,p)\).
* If \(q\geq w\) and \(k\leq p\), then \(I=kw\).

Thus the previously unresolved boundary \(q=w\) is completely covered,
including \(p\geq w\) and \(k\geq w\). The second assertion gives the
full source rank even when \(q>w\). Neither assertion supplies the exact
rank for all \(p\geq w,q>w,k>p\).

## 2. A common actual rank-one basis

Fix \(Y_0\) and write \(B=Y_0\oplus W\), with basis
\(f_1,\ldots,f_w\) of \(W\) and \(y_*=\sum_i f_i\).
Use a basis \(e_1,\ldots,e_q,g_1,\ldots,g_p\) of \(A\).

Choose \(\ell_\alpha\in W^*\) with all coordinates
\(\ell_{\alpha i}=\ell_\alpha(f_i)\ne0\), and
\(\ell_\alpha(y_*)\ne0\). Choose forms
\(m_{\alpha j}\in W^*\) satisfying \(m_{\alpha j}(y_*)=0\).
Set

\[
F_\alpha=e_\alpha^*\otimes\ell_\alpha
 -\sum_{j=1}^p g_j^*\otimes m_{\alpha j},
\quad
X_{ji}=g_j+\sum_{\alpha=1}^q
 \frac{m_{\alpha j}(f_i)}{\ell_{\alpha i}}e_\alpha.
\]

For each \(\alpha\), choose a basis \(n_{\alpha s}\),
\(1\leq s<w\), of \(\ker\ell_\alpha\). The following products form a
basis of the common annihilator of the \(q\) forms \(F_\alpha\):

\[
e_\alpha\otimes n_{\alpha s},\qquad X_{ji}\otimes f_i.
\tag{2}
\]

Indeed, every displayed product annihilates every \(F_\alpha\).
The first family is independent, and the second projects onto the
standard basis of \(\langle g_j\rangle\otimes W\). The number of
products is \(q(w-1)+pw=dw-q\), as required.
The evaluations \(F_\alpha(-,y_*)=\ell_\alpha(y_*)e_\alpha^*\)
are independent and have common kernel \(\langle g_1,\ldots,g_p\rangle\).

All witnesses will be lifts of this single actual product basis to \(B\).
No independently chosen abstract normal subspaces are introduced.

## 3. Equal lifts for all coordinates of one root

Keep the products \(e_\alpha\otimes n_{\alpha s}\) unlifted. For a chosen
\(u_j\in Y_0\), replace the second family in (2) by actual products

\[
X_{ji}\otimes(f_i+u_j),\qquad 1\leq i\leq w.
\tag{3}
\]

To vary \(Y\), use \(Y_\varepsilon=\operatorname{graph}(\varepsilon S)\)
for \(S:Y_0\to W\). The quotient representative of (3) is
\(f_i-\varepsilon Su_j\). Normalize moving annihilators so that
\(F'_\alpha(e_\beta,y_*)=0\) for all \(\alpha,\beta\).
Differentiating their actual annihilation equations gives

\[
F'_\alpha(X_{ji},f_i)=F_\alpha(X_{ji},Su_j).
\tag{4}
\]

The root representation in (2) is

\[
g_j\otimes y_*=
 \sum_{i=1}^w X_{ji}\otimes f_i
 +\sum_\beta e_\beta\otimes R_{\beta j},
\quad
R_{\beta j}=-\sum_i\frac{m_{\beta j}(f_i)}{\ell_{\beta i}}f_i.
\]

Here \(R_{\beta j}\in\ker\ell_\beta\), because
\(m_{\beta j}(y_*)=0\). The last terms are linear combinations of the
unlifted first family in (2), whose derivatives in (4) are zero. Hence
the target chart differential row is

\[
F'_\alpha(g_j,y_*)=
\left(
 \ell_\alpha\sum_i\frac{m_{\alpha j}(f_i)}{\ell_{\alpha i}}
 -w m_{\alpha j}
\right)(Su_j).
\tag{5}
\]

This is the literal derivative of the projected-normal Grassmann map.
Rescaling rows by the nonzero \(\ell_\alpha(y_*)\) only changes target
coordinates and does not affect rank.

## 4. The reciprocal hyperplane is the exact attainable row space

For a form \(\ell\) as above, let

\[
H_\ell=\left\{r\in W^*:
\sum_i\frac{r(f_i)}{\ell(f_i)}=0\right\}.
\]

The map

\[
m\longmapsto \ell\sum_i\frac{m(f_i)}{\ell(f_i)}-wm,
\qquad m(y_*)=0,
\tag{6}
\]

is an isomorphism onto \(H_\ell\). Its image is contained there by
direct cancellation. For every \(r\in H_\ell\), put

\[
\tau=\frac{r(y_*)}{\ell(y_*)},\qquad
m=\frac{\tau\ell-r}{w}.
\tag{7}
\]

Then \(m(y_*)=0\), and
\(\sum_i m(f_i)/\ell(f_i)=\tau\), so (6) is exactly \(r\).
This also proves injectivity.

The earlier common-\(\ell\) root chart only uses one hyperplane.
Allowing one normal to have a different \(\ell\) supplies its missing
direction without additional products or lifts.

## 5. Explicit simultaneous basis of \(W^*\)

For \(1\leq\alpha<w\), take

\[
\ell_\alpha=(1,\ldots,1),\qquad
r_\alpha=f_\alpha^*-f_w^*.
\]

For \(\alpha=w\), take

\[
\ell_w=(1,\ldots,1,2),\qquad
r_w=f_1^*-2f_w^*.
\]

Each \(r_\alpha\in H_{\ell_\alpha}\). The first \(w-1\) forms form
a basis of \(\{r:r(y_*)=0\}\); the last has \(r_w(y_*)=-1\).
Therefore \(r_1,\ldots,r_w\) form a basis of \(W^*\).

If \(q>w\), set \(\ell_\alpha=(1,\ldots,1)\) and
\(m_{\alpha j}=0\) for all extra normals \(\alpha>w\).
They remain independent normals through their distinct \(e_\alpha^*\)
coordinates, and do not affect the selected derivative rows.

Put \(h=\min(p,k)\). For \(j\leq h\), choose independent
\(u_j\in Y_0\) and define all \(m_{\alpha j}\), \(\alpha\leq w\),
by (7) with \(r=r_\alpha\). For \(j>h\), set \(u_j=0\) and all
\(m_{\alpha j}=0\). By (5), the selected derivative rows are precisely

\[
r_\alpha\otimes u_j,
\qquad 1\leq\alpha\leq w,\quad 1\leq j\leq h.
\]

They are independent in
\(\operatorname{Hom}(Y_0,W)^*=W^*\otimes Y_0\), and number \(wh\).
All nonselected derivative rows are zero in this witness. The constructed
literal derivative consequently has rank exactly \(w\min(p,k)\).

## 6. Generic fixed-pair quantifiers

The product-basis, residual-dimension, evaluation-rank, and chosen
differential-minor conditions are polynomial nonvanishing conditions after
clearing chart denominators. They all hold at the same actual factor
configuration (2)--(3). Thus they define a nonempty open subset of the
irreducible parameter space of actual ordered pair factors, \(y_*\), and
the Grassmann chart variable \(Y\).

Equivalently, for the nonzero numerator of the chosen differential minor,
at least one coefficient as a polynomial in the Grassmann chart variables
is a nonzero polynomial in the pair factors and \(y_*\). For generic fixed
pair factors and \(y_*\), the minor therefore remains nonzero on a
nonempty open set of \(Y\). In characteristic zero, the dimension of the
image of the rational map equals its generic differential rank. This
proves (1) with the required fixed-pair quantifiers.

The dimension bound \(I\leq\min(kw,pq)\) now proves both exact
consequences in Section 1. In particular, dominance at \(q=w\) holds
exactly when \(k\geq p\). At \(k=p,q=w\), the map has equal source and
target dimensions and is dominant and generically finite.

## 7. Verification scope

`verify.py` reconstructs the actual rank-one product basis, all annihilators,
the normalized derivative through a square raw linear solve, and the
independent expression (5). It compares the full matrices entrywise and
checks the claimed rank in two finite fields. A separate exact rational
symbolic check verifies (6)--(7) and the explicit determinant for each
tested width. These are controls of the universal proof above, not an
inference from a finite scan. There is no official proof submission or
claim of Lean verification here.

Prior dependencies for the interface and chart:
`shared-normal-chart/PROOF.md`, `projective-pencil-image/PROOF.md`.
The argument in Sections 2--6 is provided explicitly here so the newly
attainable direction can be audited without relying on a generic-normal
assumption.

## 8. General lift blocks: a full spanning lemma

The following extension was derived independently by the root researcher
and audited here. It contains a substantially larger family than the
explicit one-column construction.

Let \(1\leq u\leq w-1\), and let \(U\subseteq Y_0\) have dimension
\(u\). Choose vectors \(a_1,\ldots,a_w\in U\) such that every \(w-1\)
of them span \(U\). For example, take Vandermonde vectors at distinct
scalars. Put \(b=\sum_i a_i\). Lift \(X_{ji}\otimes f_i\) for one fixed
root \(j\) by \(a_i\), keeping all shared products unlifted.

Write \(m_i=\ell_i n_i\), so \(m(y_*)=0\) means
\(\sum_i\ell_i n_i=0\). The actual target derivative row is

\[
D(\ell,n)=\ell\otimes\sum_i n_i a_i
 -(\ell_i n_i)_i\otimes b\in W^*\otimes U.
\tag{8}
\]

As \(\ell\) ranges over forms with nonzero coordinates and nonzero sum,
and \(n\) ranges over \(\ell^\perp\), the rows (8) span all of
\(W^*\otimes U\).

**Proof.** Let \(S:U\to W\) annihilate every row. Write \(S_j\in U^*\)
for its \(j\)-th coordinate. Pairing (8) with \(S\) gives

\[
\sum_i n_i\left(\sum_j \ell_j S_j(a_i)-\ell_i(Sb)_i\right)
=n^T C\ell,
\quad
C_{ij}=S_j(a_i)-\delta_{ij}(Sb)_i.
\]

For each allowed \(\ell\), vanishing for every \(n\perp\ell\) says
\(C\ell\in\langle\ell\rangle\). The coordinates of
\(C\ell\wedge\ell\) are polynomials, so this holds for every \(\ell\)
by density. Applying it to coordinate vectors and their pairwise sums
proves \(C=\lambda I\). Its off-diagonal entries therefore give
\(S_j(a_i)=0\) for every \(i\ne j\). For each \(j\), these \(w-1\)
vectors span \(U\), forcing \(S_j=0\). Thus \(S=0\). A proper subspace
of the finite-dimensional space \(W^*\otimes U\) has a nonzero
annihilator, proving the assertion. QED.

Consequently \(q\) independently chosen allowed pairs \((\ell_\alpha,
m_{\alpha j})\) give generic row rank \(\min(q,wu)\). This follows by
successively choosing independent rows from a spanning family, then
using the resulting nonzero minor. It is a row-rank assertion for actual
lifted rank-one products, not an arbitrary-normal replacement.

## 9. Independent lift blocks and their simultaneous parameter opens

Assign each root \(j\) a disjoint subspace \(U_j\subseteq Y_0\) of
dimension \(u_j\), where

\[
0\leq u_j\leq w-1,\qquad \sum_j u_j\leq k.
\]

Within each nonzero block use the construction of Section 8. Although
the forms \(\ell_\alpha\) are shared among roots, each root's desired
rank minor is a nonzero polynomial on the **same** irreducible parameter
space with coordinates \(\ell_\alpha\) and the independently varying
forms \(m_{\alpha j}\in\{m:m(y_*)=0\}\), after clearing denominators.
The product of these finitely many nonzero polynomial numerators is
nonzero. Thus all rootwise ranks hold simultaneously with the same
actual normal basis. Their tangent covectors are supported on the
independent blocks \(W^*\otimes U_j\), so the ranks add:

\[
\boxed{I\geq \sum_{j=1}^p\min(q,wu_j).}\tag{9}
\]

For \(u_j=0\), set all that root's lifts to zero. The original product
basis remains independent. Section 6 supplies the fixed-pair generic
quantifier for the resulting single actual configuration.

There is also a closed expression for the best bound (9). Set

\[
q'=\min(q,w(w-1)),\quad a=\lfloor q'/w\rfloor,\quad
\rho=q'-wa.
\]

The first \(a\) lift dimensions on each root yield \(w\) rows each;
the next dimension, when \(\rho>0\), yields \(\rho\) more; any further
dimension yields nothing. Hence choosing the largest marginal gains gives

\[
\boxed{I\geq w\min(k,pa)
+\rho\min\{p,\max(0,k-pa)\}.}\tag{10}
\]

This is an exact optimization of the proved construction, not a claim
that (10) always equals the image dimension.

## 10. New exact general families

If

\[
q=w\ell,\qquad 1\leq\ell\leq w-1,
\]

then for **every** \(p,k\geq1\),

\[
\boxed{I=\min(kw,pq).}\tag{11}
\]

Indeed, for \(k\leq p\ell\) distribute \(k\) dimensions among the
roots with \(u_j\leq\ell\), giving rank \(kw\). For \(k\geq p\ell\)
use \(u_j=\ell\) for every root, giving rank \(pq\). Both match the
universal source/target upper bound. The earlier \(q=w\) theorem is
\(\ell=1\). New examples with \(p,q\geq w\) include \(w=3,q=6\),
\(w=4,q=8\), and \(w=4,q=12\), with arbitrary \(p,k\).

More generally, (9) gives the exact source rank \(I=kw\) whenever

\[
q\geq w,\qquad
k\leq p\min\{\lfloor q/w\rfloor,w-1\}.
\tag{12}
\]

It gives dominance \(I=pq\) whenever

\[
\lceil q/w\rceil\leq w-1,\qquad
k\geq p\lceil q/w\rceil.
\tag{13}
\]

The cap \(u_j\leq w-1\) in (12) is essential to the present proof.
For nondivisible \(q\) in the intermediate region between (12) and
(13), the direct-block construction can lose rank through remainders.
The direct-block bound alone does not remove that loss. Section 11 gives
an actual shared-lift construction that removes it in a larger specified
range.

`verify_general.py` checks the raw differentiated annihilator system for
generic deterministic coefficient choices, with shared \(\ell_\alpha\)
and disjoint lift blocks, and compares it entrywise with (8). These
controls include both sides of the source/target crossover in (11) and
nondivisible examples of (10).

Observed auxiliary control status: all 201 shapes passed modulo 1009;
the run modulo 1013 stopped at \((q,p,w,k)=(8,5,4,9)\), where the
chosen specialization had rank 35 instead of the generic bound 36.
Its full raw derivative still agreed entrywise with (8). This rank-drop
specialization is preserved in verification_general_observed.json;
it was not hidden by resampling. The deterministic main construction
below avoids this issue.

## 11. Main theorem: shared slots give an exact arithmetic family

The root researcher supplied the shared-slot idea; the argument and
slot bound below were checked here independently. The construction uses
the same literal basis (2), actual lifted second factors, and generic
fixed-pair argument of Section 6.

**Theorem.** Suppose \(p,k\geq1\), \(w\geq2\), \(q\geq w\), and

\[
q-\gcd(q,w)\leq w(w-2).
\tag{14}
\]

Then

\[
\boxed{I=\min(kw,pq).}\tag{15}
\]

**Step 1: zero-sum lifts give arbitrary rows in a small lift space.**
Fix a root \(j\) and a subspace \(U_j\subseteq Y_0\) of dimension
\(u_j\leq w-1\). Choose \(a_{j1},\ldots,a_{jw}\in U_j\) spanning
\(U_j\) with sum zero. For instance, for a basis
\(z_1,\ldots,z_{u_j}\), take

\[
a_{ji}=z_i\ (1\leq i\leq u_j),\qquad
a_{j,u_j+1}=-\sum_{i=1}^{u_j}z_i,\qquad
a_{ji}=0\ (i>u_j+1).
\tag{16}
\]

Let \(A_j:\mathbb C^w\to U_j\) send the \(i\)-th standard basis
vector to \(a_{ji}\). Then \(A_j\) is onto and
\(A_j\mathbf1=0\). For every form \(\ell\) with
\(\ell(\mathbf1)\ne0\), the restriction
\(A_j|_{\ell^\perp}:\ell^\perp\to U_j\) is onto: given
\(A_jn_0=v\), put

\[
n=n_0-\frac{\ell(n_0)}{\ell(\mathbf1)}\mathbf1.
\tag{17}
\]

It satisfies \(\ell(n)=0\) and \(A_jn=v\). Set
\(m_i=\ell_i n_i\). Because \(b_j=\sum_i a_{ji}=0\), the actual
derivative (8) is exactly

\[
D_{\alpha j}=\ell_\alpha\otimes v_{\alpha j},
\qquad v_{\alpha j}\in U_j\text{ arbitrary}.
\tag{18}
\]

The choices \(m_{\alpha j}\) are independent for each pair
\((\alpha,j)\). Thus any simultaneous prescribed rows (18) can be
realized with the same normal forms \(\ell_\alpha\), provided
\(\dim U_j\leq w-1\). This is explicit surjectivity using actual
lifted products.

**Step 2: one actual Vandermonde set of shared normal forms.**
Choose distinct positive rational numbers \(s_1,\ldots,s_q\) and set

\[
\ell_\alpha=(1,s_\alpha,s_\alpha^2,\ldots,s_\alpha^{w-1}).
\tag{19}
\]

All coordinates and coordinate sums are nonzero. Every set of at most
\(w\) of these forms is linearly independent, by the Vandermonde
determinant.

**Step 3: place derivative cells consecutively in lift slots.**
Write \(M=\min(kw,pq)\), and index the \(pq\) cells by
\(h=jq+\alpha\), where \(0\leq j<p\), \(0\leq\alpha<q\).
For each of the first \(M\) cells, assign the slot

\[
\sigma(h)=\lfloor h/w\rfloor.
\tag{20}
\]

There are \(\lceil M/w\rceil\leq k\) occupied slots. Choose the
corresponding basis vectors \(z_0,\ldots,z_{k-1}\) of \(Y_0\). For
each root \(j\), let \(U_j\) be the span of the slots occupied by its
selected cells, and use (18) to prescribe

\[
D_{\alpha+1,j+1}=
\begin{cases}
\ell_{\alpha+1}\otimes z_{\sigma(jq+\alpha)},&jq+\alpha<M,\\
0,&jq+\alpha\geq M.
\end{cases}
\tag{21}
\]

To check \(\dim U_j\leq w-1\), let \(g=\gcd(q,w)\). The full
\(q\)-cell interval for root \(j\) starts at a residue
\(jq\bmod w\) that is a multiple of \(g\), hence at most \(w-g\).
Its number of slots is at most

\[
\left\lfloor\frac{q+w-g-1}{w}\right\rfloor+1\leq w-1,
\tag{22}
\]

where the last inequality follows from \(q-g\leq w(w-2)\).
Truncating to the first \(M\) cells can only reduce this number.
Therefore every prescription (21) is simultaneously attainable by the
actual lifts (16).

**Step 4: the selected rows are independent.**
Each slot contains at most \(w\) consecutive cells. Their normal
indices are consecutive residues modulo \(q\); since \(q\geq w\),
they are distinct. Thus within a slot, (19) makes its rows independent.
Different slots belong to independent summands
\(W^*\otimes\langle z_s\rangle\), so all \(M\) selected rows are
independent. The actual derivative has rank exactly \(M\).

The single actual lifted-product configuration satisfies every required
chart condition, as in Sections 2 and 6. Its nonzero differential minor
therefore persists for generic fixed pairs and generic \(y_*\).
The source and target dimension bounds give (15). QED.

### Explicit consequences and limitations

For \(w\geq3\), condition (14) includes the entire interval

\[
w\leq q\leq w(w-2)+1
\tag{23}
\]

because \(\gcd(q,w)\geq1\). It also includes every
\(q=w\ell\), \(1\leq\ell\leq w-1\), because then
\(\gcd(q,w)=w\). In the last strip
\(q=w(w-2)+r\), \(1\leq r<w\), condition (14) holds precisely
when \(r\mid w\). Examples for all \(p,k\) are:

| \(w\) | Values of \(q\) covered by the shared-slot theorem |
|---|---|
| 3 | 3, 4, 6 |
| 4 | 4 through 10, and 12 |
| 5 | 5 through 16, and 20 |
| 6 | 6 through 27, and 30 |

This is an image-dimension result for the stated actual projected-normal
map. It does not by itself prove the original Friedland conjecture,
the general square assigned parent, or cases outside its numerical
hypotheses. For example, \(w=3,q=5\) is not settled for all \(p,k\)
by (14), although gates (12)--(13) still apply.

The deterministic pooling verifier reconstructs the literal normalized
derivative from product equations with explicit coefficients
(16)--(21), compares every entry with the prescribed slot matrix, and
checks its rank. Finite controls check the construction; the proof
is the universal argument above.

### Completed deterministic controls

The pooling verifier passed 96 literal derivative systems: 48 shapes
in each of the prime fields of orders 1009 and 1013. It also passed
four full raw solves over the rational numbers:

| \((w,q,p,k)\) | Raw derivative rank | Source / target dimensions |
|---|---:|---:|
| \((3,4,3,4)\) | 12 | 12 / 12 |
| \((3,6,3,5)\) | 15 | 15 / 18 |
| \((3,6,3,6)\) | 18 | 18 / 18 |
| \((4,9,4,9)\) | 36 | 36 / 36 |

Every one of these raw matrices agreed entrywise with (21). The product
equations and target normalization were solved before forming the
derivative; the check did not substitute the derived formula in place
of the actual equations. The complete results are in
verification_pooling.json, produced by verify_pooling.py.

The earlier explicit reciprocal-hyperplane witness independently passed
246 literal finite-field systems and 13 exact rational controls;
see verification.json. These are distinct auxiliary controls, not
additional claims about the unresolved root conjecture.
