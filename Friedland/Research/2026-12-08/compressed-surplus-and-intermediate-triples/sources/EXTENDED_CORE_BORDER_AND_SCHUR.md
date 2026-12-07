# Extended odd cores: exact strip elimination and a fixed-core Schur problem

2026-12-07 JST. This is a paper proof about actual rank-one factors.
It proves the maximal strip-to-head rank needed in the extended-core
regime. It does **not** prove that the remaining Schur rows span their
fixed core dual, and therefore does not claim a general odd-axis closure.

## 1. Statement

Let

\[
a=2t+3\ge7,\qquad h=t+c,\quad c\in\{1,2\},\qquad
\nu=2h-a+2=2c-1,\qquad q\ge1,\quad m=h+2q.
\]

Take `q` head blocks of width two in each long factor, with a common
`h`-dimensional core. In each head block put `a` pure points whose first
factors form a basis. Their two head lines and their core tails are actual
factor variables. Add `k` genuine points supported in the common core.

The first-factor bases may be unrestricted, or may respect the fixed
three-dimensional plus paired decomposition of the preceding odd partial
construction. The assertions below hold on a nonempty open in either
parameter family.

Assume

\[
\left\lceil\frac{a\nu}{4}\right\rceil\le k\le h^2.
\tag{1}
\]

Then:

1. Before the mixed long-factor arms, the exact generic conormal
   dimension is
   \[
   a(h^2-k)+a\nu q.
   \tag{2}
   \]
   All core tensors satisfying the `k` marked product conditions are
   allowed, and there are `a nu` freely reconstructible strip parameters
   in each head block.
2. The `4k` mixed head rows of each block have rank exactly `a nu` on
   that block's free strip parameters. This is a simultaneous actual-factor
   assertion, with the same `k` mixed points in every block.
3. Put `gamma=4k-a nu`. After eliminating those free parameters, each
   block leaves `gamma` actual rational Schur rows on the same fixed core
   space. The full conormal is exactly the common kernel of these rows
   and the mixed core long arms.

If also

\[
k<a,\qquad U=h^2-k\ge2h-2,
\tag{3}
\]

the mixed first factors can be independent and the fixed core space after
all mixed core arms has dimension exactly

\[
Z=a(h^2-k)-2k(h-1).
\tag{4}
\]

Thus the remaining problem is a stack of `q` actual `gamma`-row maps
on a **fixed** `Z`-dimensional space. No independently selected residual
planes are introduced.

## 2. Exact one-block equations with an arbitrary first basis

Fix a block and use its pure first factors as the coordinate basis.
Write their long factors as

\[
y_i=(1,t_i,Y_i),\qquad z_i=(1,s_i,Z_i),
\]

where `Y_i,Z_i` are core tails. Assume the `t_i` and the `s_i` are each
distinct. In one scalar first-coordinate component, let `F_i` be the
core bilinear form. Annihilating the two long arms at its own point is
equivalent to the exact representation

\[
\begin{aligned}
H_i(y,z)={}&F_i(y'-y_0Y_i,z'-z_0Z_i)\\
&+(y_1-t_i y_0)p_i(z'-z_0Z_i)\\
&+(z_1-s_i z_0)q_i(y'-y_0Y_i)\\
&+c_i(y_1-t_i y_0)(z_1-s_i z_0).
\end{aligned}
\tag{5}
\]

There are `2h+1` unknown scalar strip/corner coordinates `p_i,q_i,c_i`
after `F_i` has been fixed. The first arms at every other pure point give

\[
\begin{aligned}
p_i\!\left(\frac{Z_j-Z_i}{s_j-s_i}\right)
 +q_i\!\left(\frac{Y_j-Y_i}{t_j-t_i}\right)+c_i
 =-F_i\!\left(\frac{Y_j-Y_i}{t_j-t_i},
              \frac{Z_j-Z_i}{s_j-s_i}\right),
\quad j\ne i.
\end{aligned}
\tag{6}
\]

The coefficient matrix has `a-1` rows. Section 4 gives an explicit
full-row-rank witness. Hence every core form is allowed and the solution
space has dimension

\[
2h+1-(a-1)=\nu.
\]

This is not the overdetermined-strip regime of the earlier partial theorem.
The additional strip parameters must be retained until the mixed head
rows are imposed.

## 3. Cross-head entries impose no further condition

For blocks `b,c`, let `T_b` and `S_c` be the operators on the dual first
space with eigenvalues `t_{bi}` and `s_{ci}` in the corresponding dual
pure bases. At zero tails, the four first-coordinate vectors of a
cross-head block satisfy

\[
G_{0\rho}+T_bG_{1\rho}=0,
\qquad G_{\rho0}+S_cG_{\rho1}=0.
\]

These equations are equivalent to an invertible square system exactly
when `[T_b,S_c]` is invertible. The condition is a nonempty polynomial
open for all `a>=2`. For odd `a>=3`, combine one three-dimensional
commutator witness with two-dimensional witnesses in a block diagonal
matrix; distinct spectral shifts remove repeated eigenvalues. In dimension
three, the earlier witness

\[
D=\operatorname{diag}(0,1,2),\quad
S=\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix}
\]

has `det[D,SDS^{-1}]=-1`. In dimension two, a diagonal matrix with
distinct entries and a conjugate with both off-diagonal entries nonzero
have an invertible commutator. These witnesses also lie in the fixed
three-dimensional plus paired first-summand family.

Nonzero tails change only the right sides of these cross-head equations.
Their coefficient matrices are unchanged, so all cross-head entries are
uniquely reconstructed from the local strips and core without adding a
compatibility condition. Distinct ordered block pairs give finitely many
nonzero determinant conditions and therefore coexist on the common
irreducible actual parameter space.

In particular, after (6), the pure conormal has arbitrary `a h^2` core
coordinates and `a nu q` strip coordinates. The `k<=h^2` generic mixed
products impose `ak` independent first-arm equations on the core only,
proving (2).

## 4. The homogeneous problem is the exact width-two border

Set every `F_i=0`. Then (5) is precisely a conormal supported on the
border of an old `h`-by-`h` core with two new coordinates in each long
factor. Its annihilation by the mixed head arms is the literal predicate

\[
\operatorname{Border}(a,h,2,k,a).
\tag{7}
\]

The old points in this border are exactly the `k` mixed core points;
the `a` extra full points are exactly one pure head block. Consequently
full border rank is exactly injectivity of the `4k` mixed head rows on
the `a nu` free strip coordinates. The necessary count is

\[
4k\ge a(2h-a+2)=a\nu.
\]

The prior universal-border source stated its theorem with old width
`m>=a`, but that assumption is not used in the following construction.
For odd `a=2s+1`, it only needs `h>=s` in the two cases considered here.
Here `s=t+1`, so `h=s` or `s+1`.

### 4.1 The common interpolation calculation

Choose distinct positive `t_i`, set `s_i=t_i^2`, and reserve `s-1`
core coordinates in each of the two covector spaces. There is a further
distinguished coordinate `*`; for `h=s+1` there is one more coordinate `E`.
Set the `Z_j` reserved coordinates to powers `t_j^3,...,t_j^{s+1}`
and its `*` coordinate to `t_j`. Set the `Y_j` reserved coordinates to
powers `t_j^{s+1},...,t_j^{2s-1}` and its `*` coordinate to `t_j^3`.
All `E` coordinates are zero.

For fixed `i`, multiply the homogeneous equation (6) by `t_j+t_i`.
The columns for the corner and the reserved variables are the polynomials

\[
X+t_i,\quad D_iX^u\ (u=3,\ldots,s+1),\quad
(X+t_i)D_iX^u\ (u=s+1,\ldots,2s-1),
\]

where `D_iX^u=(X^u-t_i^u)/(X-t_i)`. They have distinct leading degrees
`1,...,2s-1`. Evaluation on the `2s` distinct nodes `t_j`, `j!=i`,
identifies the space of polynomials of degree at most `2s-1` with all
equation vectors. Let `ell_i` annihilate the displayed columns and satisfy
`ell_i(1)=1`. Since `s>=3`, its first values are

\[
\ell_i(X)=-t_i,\qquad \ell_i(X^2)=\ell_i(X^3)=0.
\]

The starred coefficients consequently satisfy exactly

\[
q_i(*)=t_i^{-3}p_i(*).
\tag{8}
\]

The other strip/corner variables are uniquely determined by these
compatible starred values and any free `E` values. Thus (6) has full
row rank: its homogeneous kernel has dimension one when `h=s`, and
three when `h=s+1`.

### 4.2 One free coordinate: h=s, nu=1

The variables are `p_i(*)`, one per first slice. Partition the slices
into groups of at most four. For each group take one mixed core point
with both long factors equal to `*` and first factor the sum of its
coordinate vectors. Its four head rows have coefficient columns

\[
(1,t_i,t_i^{-3},t_i^{-1})^T.
\]

Any at most four such columns at distinct positive nodes are independent.
After multiplying column `i` by `t_i^3`, the functions are
`X^3,X^4,1,X^2`. A polynomial in their span cannot vanish at four
distinct positive nodes unless zero: a degree-four multiple of their
root product has a nonzero coefficient of `X` by Vieta, whereas every
polynomial in this span has zero `X` coefficient. Smaller groups extend
to a group of four.

Thus `ceil(a/4)` mixed points kill all `a` strip variables. More mixed
points can be appended without decreasing rank.

### 4.3 Two free coordinates: h=s+1, nu=3

Each slice has variables `p_i(*)`, `p_i(E)`, and `q_i(E)`.
A group of four slices is killed by three mixed points: one starred
point as above, and two points supported on `E`, pairing its four
first-coordinate slices. Their two distinct head directions recover the
two `p(E)` and the two `q(E)` entries in each pair. A group of three
can be handled by three points in the same way.

For `a=3 mod 4`, use groups of four and one group of three, costing
`ceil(3a/4)` points. For `a=1 mod 4`, `a>=9`, use groups of four and
one group of five. The latter has fifteen strip variables and uses the
four-point gadget from the pinned universal-border source. Its exact
16-by-15 matrix has rank fifteen modulo 101; deleting its zero-based
row zero gives determinant 15 modulo 101.

The gadget was independently reconstructed here from its literal factors,
with all rational `t_i^{-3}` coefficients reduced modulo 101. The saved
file `five_slice_border_gadget.json` contains the factors, all sixteen
rows, and the nonzero maximal-minor determinant. Its denominators are
prime to 101, so this is an exact characteristic-zero rank witness.
Consequently all cases cost `ceil(3a/4)` mixed points.

### 4.4 Simultaneous genericity

These witnesses may have repeated marked products or special first
factors. That is permitted when proving a border determinant is a
nonzero polynomial. Its open intersects the generic mixed-product
independence open, and, when `k<a`, the mixed-first-factor independence
open. Each head block has independent pure parameters but the same mixed
points. For every block its border determinant is nonzero as a polynomial
on this common space. The finitely many block-border opens, pure
interpolation opens, and cross-head determinant opens intersect.

Therefore every block's free strip map has rank `a nu` **simultaneously
with the shared mixed factors**. No independent change of the mixed
first factors from block to block has been made.

## 5. The actual Schur rows

In the coordinates of one pure first basis, a mixed label with first
coordinates `xi_i` and actual core factors `y,z` gives the four exact
head equations

\[
\sum_i\xi_i p_i(z)=0,\qquad
\sum_i\xi_i\bigl[t_i p_i(z)+F_i(Y_i,z)\bigr]=0,
\]

\[
\sum_i\xi_i q_i(y)=0,\qquad
\sum_i\xi_i\bigl[s_i q_i(y)+F_i(y,Z_i)\bigr]=0.
\tag{9}
\]

The core-tail correction terms are retained. Coordinates `xi_i` are those
of the **same actual mixed first vector** in this block's pure basis.

Solve (6) using a fixed nonsingular row chart. Its solution is affine
linear in the global core tensor and the `a nu` free strip parameters.
Equation (9) has an injective coefficient matrix on those parameters by
Section 4. Eliminate them using a nonzero `a nu`-square minor. Exactly
`gamma=4k-a nu` remaining equations are linear in the common core tensor,
with rational coefficients in this block's actual factors and the shared
mixed factors.

Although cross-head entries have been reconstructed, they do not enter
(9): one argument of a mixed head arm is in this block's head and the
other is in the core. Thus, conditional on the fixed mixed points, this
Schur map depends only on the chosen head block. Different blocks do not
share pure head/tail variables.

## 6. The fixed core quotient and its exact dimension

First impose all mixed first arms. The scalar core space

\[
S=\{F:F(y_l,z_l)=0\text{ for every marked }l\}
\]

has dimension `U=h^2-k` on the generic product-independence open. For
one marked label, its two core long arms span a `2h-2` dimensional
subspace of `S*` when `U>=2h-2`.

To verify the last assertion directly, send that mark to `(e_1,e_1)`.
Its ordinary matrix tangent has dimension `2h-1`, and its radial product
is already among the first-arm conditions. The other `k-1` generic
products have independent projections to the complementary
`(h-1)`-square block whenever
`k-1<=(h-1)^2`, which is exactly `U>=2h-2`. They cause no additional
intersection with that tangent row space.

When `k<a`, generic marked first vectors are independent. Therefore the
core long-arm spaces `x_l tensor J_l` have direct sum dimension
`2k(h-1)`. Their annihilator in the `aU` dimensional core is a fixed
space `K` of dimension (4), independent of every head block.

After eliminating strips, the original full conormal is precisely

\[
\ker\left(\mathcal S_1\oplus\cdots\oplus\mathcal S_q:
K\longrightarrow\mathbb C^{q\gamma}\right).
\tag{10}
\]

This is an exact reduction of the original tangent equations. It is not
an assertion that the row spaces of the `mathcal S_b` are arbitrary
generic subspaces of `K*`.

At the expected count `r=aq+k`, with
`sigma=r(a+2m-2)-am^2`, direct expansion gives

\[
q\gamma-Z=\sigma.
\tag{11}
\]

Thus the dimension budget is exact, including all free strips and the
mixed radial redundancies.

## 7. The remaining gamma=1 criterion is sufficient but not yet proved

Fix the common mixed points on the above nonempty open. If `gamma=1`
and the family of **actual** one-block Schur rows spans `K*` as the pure
block parameters vary, then independent blocks give generic stack rank
`min(q,Z)`. Indeed one can choose independent rows successively from a
spanning family until dimension `Z`, obtaining a nonzero minor on the
product of the independent block parameter spaces. This minor intersects
all cross-head determinant opens already identified above.

At the expected rank, (11) gives `q>=Z`, so that spanning statement would
prove full tangent span. It is the precise unproved step in this route.
The single-row family need not be a dense subset of projective `K*`;
linear spanning is sufficient.

When `gamma=3`, mere spanning of the union of all available rows safely
gives a construction with `q>=Z` by selecting one independent row per
block. It does not justify the optimal `q>=ceil(Z/3)` bound: all
three-row spaces could have a common intersection. A stronger actual
joint-rank statement is needed for the latter conclusion.

## Provenance and scope

The border construction is independently specialized from
`Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md`,
Git blob `8a13ad2749218954d25d2368d71983664490c57e`, already saved at
`continuation_sources/universal_border.md`. The new point is that its
literal construction applies at old core widths `h=t+1,t+2`; the
previously stated `m>=a` restriction is unnecessary for this homogeneous
strip-to-head application. The earlier cross-head reconstruction and
actual mixed-arm formulas are in `continuation_coupled_rows/ODD_PARTIAL_RANK.md`
and `MIXED_MAP.md`.

Only the fixed 16-by-15 border gadget was recomputed for this note. No
new broad rank scan was used. The argument proves the strip rank and
the exact Schur reduction, not the presently missing Schur-family span,
the full odd sector, or a Lean theorem.
