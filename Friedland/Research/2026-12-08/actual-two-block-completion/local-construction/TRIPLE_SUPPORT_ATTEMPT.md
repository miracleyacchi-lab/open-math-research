# Three-support continuation: an exact three-column core, still unresolved

2026-12-08. This note proves a reduction for the next family; it does
**not** prove that its remaining core determinant is nonzero. It does
not change the completed two-block theorem in `PROOF.md`.

## 1. The family and a fixed support pattern

Let

\[
a=2s\ge6,\qquad b=2a-1,\qquad c=3a,\qquad r=a^2.
\tag{1}
\]

Then `a+b+c-2=3b`, so `r(a+b+c-2)=abc`. Split the first
space into `s` planes `U_g`. Give every group `b` pure full
labels and use `s` additional mixed labels, for a total
`sb+s=a^2=r`. Mixed label `alpha` has components in precisely
the three groups

\[
S_\alpha=\{\alpha,\alpha+1,\alpha+2\}\pmod s.
\tag{2}
\]

Every group is incident to three mixed labels. The components
of their first vectors are independently variable, while each
mixed label has only one shared pair of long factors.

The predecessor's two-support cycle cannot simply be declared
sufficient here. This note investigates the actual three-support
model and retains its remaining geometric condition explicitly.

## 2. All but one C-cell can be filled uniformly

Split `C` into `a` three-dimensional cells. In each of the first
`a-1` cells, place **two pure labels per first-plane group**, and
no mixed label. In the last cell, place **one pure label per
group and all s mixed labels**. Thus every cell has exactly `a`
labels, each group has `2(a-1)+1=b` pure labels, and no label is
added or duplicated.

Write

\[
P_g=\operatorname{span}\{x_l\otimes y_l:
 l\text{ is one of the b pure labels in group }g\}
\subset U_g\otimes B.
\tag{3}
\]

The pure C-arms impose the columnwise annihilation of `P_g` in
every cell. Choose the `b` pure B factors in each group to be
independent and its projective first factors to be distinct,
which are nonempty open conditions.

Fix one ordinary three-dimensional cell. For group `g`, choose
its two own C factors independent, with annihilator line
`<ell_g>` in the dual of this cell. At either own C factor,
the group's own B-arm restricts its first covector to one line.
The other `b-1` pure C-arm conditions and its own first arm
then force the complete group column to vanish, exactly as in
Section 4 of `PROOF.md`. Hence this group's cell conormal is

\[
Q_g=F_g\otimes\ell_g,\qquad F_g\in P_g^\perp.
\tag{4}
\]

Choose the `ell_g` so that any three are independent, and choose
each own C factor in its prescribed plane avoiding all other
annihilator planes. These are compatible nonempty open choices
in the fixed three-dimensional cell. Every other group's pure
label then gives the actual equation `F_g(y_l)=0` in `U_g^*`.
There are `a-2` such labels, so their B factors span a space
`Y_g` of dimension `a-2`.

In `U_g tensor (B/Y_g)`, whose dimensions are `2 by (a+1)`,
the `b=2a-1` actual pure rank-one pairs leave exactly three
conormal dimensions. The quotient-defining factors come from
other groups, so the projected pure pairs are freely varying
actual factors.

The C-arm of mixed label `alpha`, restricted to this cell, is

\[
\sum_{g\in S_\alpha}
 F_g(x_{g\alpha},y_\alpha)\,\ell_g=0.
\tag{5}
\]

The three covectors in this sum are independent. Thus it forces
all three scalar evaluations separately. Every group consequently
receives three additional actual rank-one conditions. Together
with its `b` pure pairs, their number is
`b+3=2a+2=dim(U_g tensor (B/Y_g))`. Generic actual rank-one
vectors span this quotient, so `F_g=0`.

Each individual spanning minor is nonzero on the common factor
space: its three incident mixed first components are free, its
three mixed B factors are labels outside its pure list, and its
quotient is defined by other pure labels. Multiplying the finitely
many nonzero minors gives simultaneous saturation of all groups
and all `a-1` ordinary cells. This proves their filling without
any assumption of independently generic image spaces.

## 3. The exact remaining core

The last cell has dimensions

\[
A\otimes B\otimes D,
\qquad\dim A=a,\quad\dim B=2a-1,\quad\dim D=3.
\tag{6}
\]

Its system consists of exactly:

- `s` full pure labels, one in each plane `U_g`;
- `s` full mixed labels with the three-support pattern (2);
- `s(b-1)=a(a-1)` additional C-only pairs
  `x_l tensor y_l tensor D`, with `b-1` pairs in each `U_g`.

The extra pairs are the original pure labels in the ordinary
cells. Their long C-arms reach the last cell and are retained;
their actual first and B factors are shared with those cells.
This is not an independent-label replacement of the global
configuration. Its dimension budget is exactly

\[
a(a+b+3-2)+3a(a-1)=3ab.
\tag{7}
\]

**Conditional conclusion.** If this actual core has a nonzero
maximal minor, the full `r=a^2`-point three-support construction
for (1) follows. Its minor pulls back nontrivially to the global
factor space, since forgetting the ordinary C factors projects
onto all the core data. Its nonvanishing can be intersected with
the established ordinary-cell opens by taking a product. No
uniform proof of this core minor is supplied here.

## 4. An explicit actual pencil form of the remaining determinant

This provides a smaller, precise target for further work. Choose
bases `(u_(g,0),u_(g,1))`. The `b` pure rank-one pairs in group
`g`, including its one core label, can be written
`(u_(g,0)+lambda_l u_(g,1)) tensor y_l`, with the `y_l` a basis
of `B`. Define the actual diagonalizable operator

\[
T_g y_l=\lambda_l y_l.
\tag{8}
\]

The annihilator of `P_g` is the graph of `-T_g^*`. Thus the
group core conormal has row form

\[
Q_g=(-H_gT_g,H_g),\qquad H_g:B\longrightarrow D^*.
\tag{9}
\]

Index the `a` full core labels by `l`; pure label `g` has
factors `(y_g,z_g)` and is an eigenpair of `T_g`. On the open
where its eigenvalue is simple, its own first and B-arms give
`z_g^T H_g=0`. All full first arms further impose, for every
`g,l`,

\[
z_l^T H_g y_l=0,
\qquad z_l^T H_gT_g y_l=0.
\tag{10}
\]

For mixed label `alpha`, let its component in group `g` be
`p_(g,alpha) u_(g,0)+q_(g,alpha) u_(g,1)`. Its remaining
actual equations are

\[
\begin{aligned}
\sum_{g\in S_\alpha}
 H_g(q_{g\alpha}I-p_{g\alpha}T_g)y_\alpha&=0\quad\text{in }D^*,\\
\sum_{g\in S_\alpha}
 z_\alpha^T H_g(q_{g\alpha}I-p_{g\alpha}T_g)&=0\quad\text{in }B^*.
\end{aligned}
\tag{11}
\]

All factors in (8)–(11) are actual shared factors of the core.
There is no replacement of `T_g` by an independently chosen
evaluation image.

For a useful generic chart, the `a` core B vectors are independent,
and for each group the following `b=2a-1` vectors form a basis:
all the `y_l`, and the `T_g y_l` with `l!=g`. This open is
nonempty while preserving a simple eigenpair at `y_g`: take
the other `a-1` Y directions to a complementary `(a-1)`-space
and pair them back by distinct invertible two-by-two blocks.
Then (10) and `z_g^T H_g=0` leave exactly `2a` parameters per
group. For `l!=g`, each of the two covectors `H_g y_l` and
`H_gT_g y_l` lies in the one-dimensional annihilator of
`span(z_g,z_l)`; `H_g y_g` has two dimensions. The total is
therefore `s(2a)=a^2`.

In (11), the first output already annihilates `z_alpha` and
the second already annihilates `y_alpha`, by (10). Each mixed
label supplies a `2+(b-1)=2a`-dimensional target. Removing
these two automatic radial redundancies gives an **actual
square system of size a^2**, with entries rational in the
chosen generic chart and polynomial after clearing its pivot
denominators.

The unresolved obligation is that this square determinant is
not identically zero for every `s>=3` with the support pattern
(2). Counting its rows and columns, or allowing its image
spaces to vary independently, does not prove this. The earlier
two-support complementary-image theorem does not apply to
this three-column core.

Root checked this exact core independently using the original derivative
columns in `../core_check.py`, with the C-only pairs represented by
zero C factors and with the prescribed three-block first supports.
The same fixed integer tuples at GF1009 and GF1013 give partial/final
ranks `162/198` in ambient198 for a=6 and `296/360` in ambient360
for a=8. Thus the respective residual square systems have ranks36
and64. The record is `../CORE_CHECK.json`; no rank-based retries were
used. These are certificates for the two stated cores, not a proof
for all a. The earlier unrestricted full-C controls for (6,11,18)
alone would not test this three-column specialization.
