# A width-one border and both width parities for every odd first axis

2026-12-07 JST. This is an explicit actual-factor construction and its
mathematical consequence. It does not claim formal Lean verification,
literature priority, or closure of every odd square width.

## 1. Width-one border theorem

Let

\[
a=2s+1,\qquad s\ge1,\qquad m\ge a,
\qquad u=\lfloor s/2\rfloor,
\qquad v=\lceil s/2\rceil.
\]

Then the literal border of one new coordinate in each long factor is
surjective using the new-coordinate arms of `r` old points and `s+1`
additional full points whenever

\[
r\ge s(m-u).
\tag{1}
\]

In the earlier notation, this proves

\[
\operatorname{Border}(a,m,1,r,s+1).
\]

The condition is sufficient; no assertion of its necessity is made.

### Actual conormal proof

Write the new long coordinates as `y_0,z_0` and the old vectors as
`y',z'`. A conormal supported on the border has the unique form

\[
T(x,y,z)=y_0\,p(x,z')+z_0\,q(x,y')+y_0z_0\,c(x),
\tag{2}
\]

where `p,q` are bilinear and `c` is a first-factor covector. The old-old
core of this conormal is zero by definition of the border.

Take `l=s+1` extra points with first factors `e_1,...,e_l`, and with
both new long coordinates equal to one. At the `j`-th extra point, the
long arms in old directions first force

\[
p(e_j,\cdot)=q(e_j,\cdot)=0.
\]

The new directions then force `c(e_j)=0`. Thus all three coefficient
forms vanish on the first `l` first-coordinate directions. There remain
`a-l=s` first-coordinate slices to handle.

Choose the old tails of the extra points as follows. The first has
`(Y_1,Z_1)=(0,0)`. Of the remaining `s` points, give `u` the tails
`(0,E_j)` for distinct old coordinate units in the `Z` space, and give
`v` the tails `(E_j,0)` for distinct old coordinate units in the `Y`
space. This uses exactly `1+u+v=s+1` extra points.

The first arms at these extra points are, for every remaining slice `i`,

\[
p_i(Z_j)+q_i(Y_j)+c_i=0.
\]

The zero-tail point kills `c_i`. The other points kill the chosen `u`
coordinates of `p_i` and the chosen `v` coordinates of `q_i`. Consequently
there remain `m-u` coordinates of `p_i` and `m-v` coordinates of `q_i`.

For each of the `s` surviving first slices, take `m-u` old points whose
first factor is that slice's coordinate unit. Choose their `z'` factors
to be a basis of the remaining `p_i` coordinate directions. Choose their
`y'` factors so that the remaining `q_i` coordinate directions are all
represented, repeating a nonzero coordinate vector if necessary. This
is possible because `m-v<=m-u`.

The two new-coordinate arms of an old point give exactly

\[
p_i(z')=0,\qquad q_i(y')=0.
\]

All remaining conormal coefficients vanish. The old-point count is
`s(m-u)`, proving (1). Additional old points can be appended without
decreasing rank. Every factor used is an actual vector in the required
spaces; repeated first factors or coordinate vectors are permitted.

## 2. Gluing to a span witness

Suppose `Spans(a,m,r)` holds and (1) holds. A nonzero maximal old-span
minor is a polynomial in the old factors. The constructed nonzero border
minor is a polynomial in those same old factors and the `s+1` new factors.
Their nonempty opens intersect in the irreducible full parameter space.
Thus it is unnecessary for the explicit old factors of the border
witness to coincide with an already chosen span witness.

At a common choice, first generate the desired border tensor and then
correct its old-block remainder with old tangent columns. Therefore

\[
\operatorname{Spans}(a,m,r)
\Longrightarrow
\operatorname{Spans}(a,m+1,r+s+1)
\quad\text{if }r\ge s(m-\lfloor s/2\rfloor).
\tag{3}
\]

This is a one-step implication on the original literal tangent map.
No independent residual-space assumption, cross predicate, or unaccepted
reduction is used.

## 3. The inherited odd perfect seed

For every odd `a>=7`, put

\[
s=(a-1)/2,\qquad d=a-2=2s-1,
\qquad g=\frac{ad-1}{2}=2s^2-1,
\qquad M=dg.
\tag{4}
\]

The pinned uniform odd-grid theorem supplies the actual full-span seed

\[
\operatorname{Spans}(a,M,g^2).
\tag{5}
\]

The arithmetic is perfect:

\[
a+2M-2=ad^2=:D_0,
\qquad aM^2=g^2D_0.
\]

The exact source is Git blob
`903041c9b891409b5763a54354e3908e60b0d61e` in
`miracleyacchi-lab/open-math-agents`, saved here as
`deps/UNIFORM_ODD_GRID_SOURCE.md`. Its Sections 1–5 prove a local
distinguished-center grid map for every odd `d>=3`:

- A two-by-two short-axis cell is filled by independent long-coordinate
  blocks of dimensions two and three. The dimension-three block is a
  fixed integer-unimodular arm matrix.
- Partition the short axes into coordinate pairs and one singleton.
  The singleton cross sector is an explicit coordinate-basis embedding
  with exactly `d` missing rows, filled by the shared central variation.
- Each pair-pair determinant and the cross-sector determinant is a
  nonzero polynomial on the same supported actual-factor space. Their
  product gives a simultaneous assignment.
- A two-long-coordinate base supplies the common distinguished center;
  appending the odd increment gives first dimension `d+2=a`, group
  count `g=d+(d^2-1)/2`, and width `M=dg`.
- The literal cell-supported tangent variables and a common product of
  cell minors give the global `g`-by-`g` grid span.

This source was read in full for its parameter matching and actual
support/gluing steps. The seed remains an inherited proof dependency;
the width-one construction in Sections 1–2 does not depend on its
particular grid factors.

The fixed three-long-coordinate pair-pair arm matrix was independently
reconstructed from the source's six literal arm factors in this audit.
Exact rational elimination gives integer determinant `+1`, with rows
ordered `(long coordinate, first short coordinate, second short coordinate)`.
Its complete twelve-by-twelve matrix and factors are saved in
`odd_grid_pair_three_certificate.json`. The arbitrary-dimensional seed
still follows from the source's supported direct sums and common-open
argument; this one fixed determinant is its finite base, not a finite
scan used to infer a general result.

## 4. Both parity tails, with exact ceilings

The previously audited universal width-two border gives the odd widths
from (5): for every `j>=0`,

\[
\operatorname{Spans}(a,M+2j,g^2+aj).
\tag{6}
\]

For completeness, these are exactly the expected ranks. Their slack is

\[
(g^2+aj)(D_0+4j)-a(M+2j)^2=j,
\]

which is nonnegative and strictly below the denominator `D_0+4j`.
The width-two border applies at every step; its old-point threshold is
below the expected count as proved in its source.

The new width-one border also applies at every width in (6). Its old-point
capacity gap is the exact positive quantity

\[
\begin{aligned}
g^2+aj-s(M+2j-u)
 &=g(g-sd)+(a-2s)j+su\\
 &=g(s-1)+j+su>0,
\end{aligned}
\tag{7}
\]

where `u=floor(s/2)`. Hence (3) proves

\[
\operatorname{Spans}(a,M+2j+1,g^2+aj+s+1).
\tag{8}
\]

This also has the exact expected number of points. Its slack is

\[
\begin{aligned}
&(g^2+aj+s+1)(D_0+4j+2)-a(M+2j+1)^2\\
&\hspace{35mm}=\frac{D_0+3}{2}+3j.
\end{aligned}
\tag{9}
\]

The right side is nonnegative, and its difference from the denominator
is

\[
(D_0+4j+2)-\left(\frac{D_0+3}{2}+3j\right)
=\frac{D_0+1}{2}+j>0.
\]

Thus (8) is at the ceiling count, rather than one point above it.

### Uniform two-parity tail theorem

For every odd integer `a>=7` and every integer

\[
m\ge M(a)=\frac{(a-2)(a(a-2)-1)}2,
\tag{10}
\]

the literal complex tangent map has full span at

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

This supplies both width parities from a single inherited odd perfect
seed. It is an actual general border theorem followed by exact induction,
not a finite-to-infinite rank extrapolation.

## 5. Exact assigned witness and scope

Each full-span construction gives a nonzero maximal minor of the original
polynomial Jacobian. Its total degree is at most `2am^2`. The product grid
`{0,...,2am^2}` cannot annihilate that nonzero polynomial, by induction
using the univariate root bound. Therefore every format in (10) has the
exact fixed factors in `Fin(2am^2+1)` required by the original assigned
square parent, with surjectivity and the subsequent target-tensor
quantifier in the original order. The standard dimension bound supplies
the matching complex generic rank equality.

This theorem leaves the finite range `a<=m<M(a)` for each fixed odd first
axis. It does not bound the first axis or solve the whole remaining odd
sector. The case `a=5` is not asserted, and is excluded from the assigned
parent. The case `a=3` has its separate earlier even-width argument.

The fixed seed and the width-two step are pinned prior dependencies. The
width-two source is
`assigned-square-parent-universal-border/PROOF.md`, Git blob
`8a13ad2749218954d25d2368d71983664490c57e` in the research repository.
Its actual odd construction, including the fixed five-slice gadget where
needed, has the same common-open gluing argument used here.

No new broad numerical test is needed for the width-one theorem or the
two-parity arithmetic. No claim of Lean-kernel verification, official
acceptance, or literature novelty is made.
