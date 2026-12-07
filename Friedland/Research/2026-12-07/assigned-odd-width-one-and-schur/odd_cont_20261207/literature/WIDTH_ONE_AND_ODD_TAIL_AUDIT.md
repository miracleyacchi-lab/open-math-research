# Independent audit: width-one border and both odd-axis parity tails

2026-12-07 JST. This is an independent mathematical audit of the proposed
width-one border, its critical-rank arithmetic, and the pinned odd-grid
seed on which the resulting tail theorem depends. It is not a Lean run
or an official submission. No gap was found in these arguments.

## 1. Definitions and exact source matching

Use vector-space dimensions. Write `Spans(a,m,m,r)` for surjectivity of
the full literal tangent map at `r` genuine triples, and

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

The original `Border(a,m,h,r,l)` is the projection of all three tangent
arms of `l` extra points in `(a,m+h,m+h)`, together with just the two
new-coordinate long-factor arms of `r` old points supported in the old
`m` by `m` block, onto rows outside that old block. Thus the width-one
predicate used below is exactly `Border(a,m,1,r,l)`.

I fetched the entire original ancestor by Git blob
`673c04b5d83642f872bcde896424ac50edd7ae1e` and verified its Git object hash
after saving it as `dependencies/ORIGINAL_GRID_DEFINITIONS.lean`.
Its `Spans`, `Border`, `Grid.LocalSpan`, `Grid.simultaneous_local`, and
`Grid.spans_of_cell` definitions and arguments agree with the mathematical
maps used here. In particular, old first-factor variations do not appear
in the projected border map.

The odd-grid proof was fetched by blob
`903041c9b891409b5763a54354e3908e60b0d61e` and independently hash matched;
its exact text is `dependencies/UNIFORM_ODD_GRID_ARMS_PROOF.md`.
The width-two theorem used for propagation is the already available
`continuation_sources/universal_border.md`, Sections 2 and 2.4. The
present audit does not rerun the earlier fixed five-slice gadget from
that width-two proof.

## 2. The width-one theorem

Let

\[
a=2s+1,\quad l=s+1,\quad
u=\lfloor s/2\rfloor,\quad v=\lceil s/2\rceil,
\quad m\ge v.
\]

Then

\[
r\ge s(m-u)\quad\Longrightarrow\quad
\operatorname{Border}(a,m,1,r,s+1).
\tag{1}
\]

This sufficient theorem works already for `s>=1`; the intended tail
application has `s>=3`. It does not claim that `s(m-u)` is the smallest
possible rank for the general border predicate.

### 2.1. Full conormal calculation

Write long vectors as `(y0,y')` and `(z0,z')`. Every dual tensor supported
on the border has a unique expression in each first slice:

\[
H_i(y,z)=y_0p_i(z')+z_0q_i(y')+c_i y_0z_0.
\tag{2}
\]

Take the `l` extra points

\[
(x_j,y_j,z_j)=(e_j,(1,Y_j),(1,Z_j)),\qquad 1\le j\le l.
\]

The two full long-factor arms at point `j` force `p_j=q_j=0` and then
`c_j=0`. This uses variations along every old coordinate as well as the
new coordinate. Therefore all of the first `l` slices vanish completely.

The first-factor arm at point `j` gives, in each remaining slice,

\[
p_i(Z_j)+q_i(Y_j)+c_i=0.
\tag{3}
\]

Choose one extra point with `Y=Z=0`, next `u` points with `Y=0` and `Z`
the first `u` old coordinate units, and the last `v` with `Z=0` and `Y`
the first `v` units. There are exactly `1+u+v=s+1` points. Equations (3)
kill `c_i`, the first `u` coefficients of `p_i`, and the first `v`
coefficients of `q_i` for every remaining slice `i`.

There are `a-l=s` remaining first slices. On each one, only `m-u`
coefficients of `p_i` and `m-v` coefficients of `q_i` remain.

### 2.2. The actual old-point arms

An old point `(x,y',z')`, with both new coordinates zero, contributes
exactly the two projected equations

\[
\sum_i x_i p_i(z')=0,\qquad
\sum_i x_i q_i(y')=0.
\tag{4}
\]

For each remaining slice `i`, use `m-u` old points with `x=e_i`. Let
their `z'` vectors enumerate the surviving `p_i` coordinate units. Let
their `y'` vectors enumerate the surviving `q_i` units; if `v=u+1`, the
single extra `y'` can be any already used or already eliminated nonzero
coordinate unit. Equations (4) kill every remaining coefficient. No
old point is used for a nonexistent first-factor border arm, and there
is no coupling between different remaining slices.

The total number of old points is exactly `s(m-u)`. Extra old points may
be added because adding tangent columns cannot reduce rank. This proves
(1) directly from the original border definition, with actual factors.

## 3. Auditing the odd-grid seed, Sections 1–5

For an odd integer `d>=3`, set

\[
h=(d-1)/2,\qquad H=(d^2-1)/2.
\]

The source constructs `H` arms of each kind and a central long-factor
variation in dimensions `d` by `d` by `d`. The actual map is

\[
T_{ijk}=\sum_l u_{li}b_{lj}c_{lk}
       +\sum_l a_{li}v_{lj}e_{lk}+p_iq_jw_k.
\tag{5}
\]

### 3.1. Pair-pair cells

The 2-dimensional long block is a permutation-matrix witness. I
independently reconstructed the source's three U-arm and three V-arm
factors for the 3-dimensional long block, ordering rows `(k,i,j)` and
columns `(U arm,i)` followed by `(V arm,j)`. Exact integer elimination
gives determinant `+1`. Its inverse is integral and both inverse
products are the 12-dimensional identity. This is a fixed exact
calculation, not a sampled rank claim.

Every odd `d>=3` is `3+2n`, so embedding these long blocks on disjoint
coordinates gives the required `4d` by `4d` pair-pair witness.

### 3.2. Cross-sector count and missing coordinate rows

Partition both short factors into `h` pairs and one singleton. Put `d`
U-arms on every B-pair and `h` on its singleton, and the symmetric
V-arms on A. Each kind has `hd+h=H` arms.

The cross sector consists of `h` pair-singleton cells, `h`
singleton-pair cells, and one singleton-singleton cell. It has

\[
d(4h+1)=d(2d-1)
\]

rows. Its arm columns total

\[
4hd=d(2d-2).
\]

The `d` central columns make this sector square. In the explicit source
specialization, pair-singleton cell `i` is missing only its first short
coordinate at long coordinate `y_i`; singleton-pair cell `j` is missing
only its first short coordinate at `x_j`; the singleton-singleton cell
is missing only long coordinate `z`. Every other row has its own
coordinate arm column. The missing rows correspond bijectively to the
`d` long coordinates, and the central map restricts to the identity
up to row order because the specified components of `p,q` are one.
The cross determinant is therefore a unit.

### 3.3. Shared factors and simultaneous determinants

Each noncentral arm column has a variable coordinate in one short block
and a fixed short factor supported in one other short block. It is
therefore supported in a single short-axis cell. The central columns
can meet every cell. Ordering the cross sector first gives a block
triangular matrix with that cross block and all pair-pair blocks on the
diagonal.

The pair-arm lists are genuinely shared across multiple cells. This
causes no independence assumption in the proof: each individual
diagonal determinant is a nonzero polynomial on the **same** affine
space of allowed short-supported factor lists, with the same fixed
`p,q`. Their finite product is nonzero in its polynomial coordinate
ring. Thus a single simultaneous choice exists over the infinite field
of complex numbers. The source explicitly supplies separate witnesses
only to prove nonvanishing of each polynomial, then uses this product
argument; it does not prescribe independent residual spaces.

### 3.4. The shared central point in the two-coordinate base

Choose bases `(p,P1,...,P[d-1])` and `(q,Q1,...,Q[d-1])`. On the new
2-dimensional long block use U-arm zero `(q,f0)`, all other U-arms
`(Qj,f1)`, V-arm zero `(p,f0)`, and other V-arms `(Pi,f0+f1)`.

In a short basis cell other than `(0,0)`, the selected two long vectors
are respectively `(f0,f0+f1)`, `(f1,f0)`, or `(f1,f0+f1)`, hence
independent. Cell `(0,0)` is filled by the central variation. The two
zero-index arms have the same long factor `f0` and the exact short
factors `p,q` required by the central point. The full base has
`2d²` rows and `2d²+2` columns; the two excess columns are harmless.

Append the increment (5) on a disjoint long block. Its central
variation uses the independent coordinates of `w` in that block,
whereas arm zero remains in the two-coordinate base. Thus the actual
map is a direct sum, with one genuine shared central point, not a
collection of unrelated centers. Additional increments work identically.

For `t>=0`, this proves the local arm map with

\[
a=d+2+dt,\quad g=d+(t+1)H,\quad m=dg.
\]

### 3.5. Exact match to the original grid gluing

The ancestor's `LocalSpan` is (5), with the U-list indexed by points of
one column and the V-list by points of one row. Their intersection is
the central point. The preceding shared-arm agreement is exactly the
condition needed to assign those two lists to actual grid factors.
Every other grid factor can be chosen freely.

For a target cell `(I,J)`, U variations use the short-coordinate block
`I` at the `g` points in column `J`; V variations use block `J` at the
points in row `I`; the central long variation belongs to point `(I,J)`.
These variation coordinates are disjoint between distinct target cells.
The factors remain shared. Nonempty local-minor opens for all cells
coexist by the same polynomial product argument, exactly as in the
ancestor's `simultaneous_local` and `spans_of_cell`. Therefore

\[
\operatorname{Spans}(a,dg,dg,g^2)
\]

follows for this precise original tangent map. There is no switch to an
unrestricted local Jacobian. Finally,

\[
a+2dg-2=ad^2
\]

shows that its point count is the expected critical rank.

## 4. Both parity tails for every odd first dimension

Take any `a=2s+1>=7` and set

\[
d=a-2=2s-1,\quad g=(ad-1)/2=2s^2-1,\quad
M=dg,\quad D_0=ad^2.
\]

The source theorem at `t=0` gives `Spans(a,M,M,g²)`, and `M>=a`.
Both `d,g,M,D0` are odd.

For every integer `j>=0`, put `m=M+2j` and `r=g²+aj`. Exact expansion
gives

\[
r(a+2m-2)-am^2=j.
\tag{6}
\]

Because `0<=j<D0+4j`, this proves `R_a(M+2j)=g²+aj`.
The universal width-two border applies at each expected rank and adds
exactly `a` points. Its one-step gluing therefore proves all these odd
widths.

At the following even width, put `r'=r+s+1`. Then

\[
r'(a+2(m+1)-2)-a(m+1)^2=(D_0+3)/2+3j.
\tag{7}
\]

This slack is nonnegative, while denominator minus slack is
`(D0+1)/2+j>0`. Hence

\[
R_a(M+2j+1)=g^2+aj+s+1.
\tag{8}
\]

The width-one capacity at `m` is available, since

\[
r-s(m-u)=g(s-1)+su+j>0.
\tag{9}
\]

Thus (1), (8), and single-step gluing prove every even width immediately
after an already proved odd width. Equivalently one can apply (1) only
at `M` and then propagate the second parity with the width-two theorem.

**Audited conclusion:** for every odd `a>=7` and every

\[
m\ge (a-2)\frac{a(a-2)-1}{2},
\]

the literal tangent map is onto at `R_a(m)` points. The parent requires
finite integer factors as well; the standard nonzero-minor grid
argument in the width-two source gives those same bounded witnesses.

The new conclusion closes the other parity of this uniform tail.
Widths `a<=m<M` remain outside this tail theorem, apart from previously
established cases. The result does not by itself close all odd formats,
the entire assigned parent, or the full Friedland conjecture.

## 5. Exact checks performed

`check_width_one_tail.py` reconstructs the fixed 12-by-12 pair gadget
from its actual factors, verifies determinant `+1` and its integral
two-sided inverse, and checks identities (6), (7), (9) symbolically.
`width_one_tail.log` records the executed result. These checks support
the independent proof audit; they are not extrapolated to arbitrary
dimensions. No new broad finite scan or Lean computation was performed.
