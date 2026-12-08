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
