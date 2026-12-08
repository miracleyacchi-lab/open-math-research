# Actual two-block complementary images by a two-column decomposition

2026-12-08. Baseline main `06c6933`; the latest Friedland ledger tail
was read before this continuation. This is a paper proof in the actual
shared-factor parameter space. It closes conditions (25) of
[the preceding allocation proof](../../shared-factor-completion/allocation/PROOF.md)
for its specified family. The full Friedland conjecture is not claimed.

## 1. Exact local statement and labels

Let `b=2s>=6`, `c=2b+2`, and `r=s(b+1)=b(b+1)/2`. Work over
`C`, with first space `A=U direct-sum V`, `dim U=dim V=2`, and
`dim B=b`, `dim C=c`. All the following `r` labels have first arms
`A tensor y_l tensor z_l`:

- `b` pure U labels, with their two long arms;
- `b+1` pure V labels, with their two long arms;
- one shared mixed label `alpha`, with both its U and V first-factor
  components nonzero and with its two long arms;
- `r-2b-2=(b+1)(s-2)` additional first-arm-only labels.

No labels in this list are independent substitutes for labels in the
original problem. In particular the same `y_alpha,z_alpha` occur in
the first arm and both long arms of the mixed point.

**Theorem.** The exact generic conormal dimension of this restricted
four-dimensional first-space system is `b+1`. Before adding the mixed
label's long arms, the two local conormals have dimensions `3b` and
`b+1`. Its actual shared long-arm evaluation therefore has rank `3b`
on their `(4b+1)`-dimensional direct sum. The two evaluation images,
of dimensions `2b-1` and `b+1`, are complementary in their common
`3b`-dimensional target.

The dimension lower bound is already rigorous. By the retained
[exact local pair theorem](../../../2026-12-07/exact-pair-rectangular/PROOF.md),
at fixed total `r` the pure U system has conormal dimension at least
`F_2(b;r)=3b`, and the pure V system at least
`F_2(b+1;r)=b+1`. These are universal lower bounds because the
generic rank is the maximal rank of a polynomial matrix. The mixed
label adds at most `b+c-2=3b` dimensions modulo its counted first
arm. Thus the final conormal always has dimension at least `b+1`.
We construct a common-factor system attaining this bound.

## 2. Two elementary generic-span facts

### 2.1. Rank-one pairs after a fixed quotient

Let `E` have dimension two, `W` have dimension `m`, and fix
`e_0 in E`, `w_* in W`, both nonzero. For `N` generic actual
rank-one vectors `x_i tensor w_i`, the span of those vectors and
`e_0 tensor w_*` has dimension `min(2m,N+1)`.

Choose a basis of `E tensor W` containing `e_0 tensor w_*` and
use the other coordinate rank-one vectors to witness a nonzero
minor. The same minor is nonzero on a nonempty open of the actual
factor product. Restrict to the open where the first coordinate
of every first vector is nonzero, normalize that coordinate to one,
and absorb its previous value into the corresponding second factor.
Then require all `lambda_i` to be nonzero and pairwise distinct;
these are further nonempty open conditions and do not change the
generic rank. This assertion can be applied in any quotient of `B`
whose defining vectors belong to labels outside the displayed
rank-one list: the remaining `B` factors project freely to the
quotient.

### 2.2. One compatibility vector from b actual U points

Fix a nonzero `y_* in B`, put `B'=B/<y_*>`, and choose
`y_1,...,y_b` to be a basis of `B` such that their projections to
`B'` have a unique relation

\[
\sum_{j=1}^{b}\gamma_j\bar y_j=0,
\qquad\gamma_j\ne0\text{ for every }j.
\tag{1}
\]

These are nonempty open conditions: take `y_*` with every coordinate
nonzero in the chosen basis. For nonzero slopes `lambda_j`, the
equations on `h,u in (B')^*`

\[
-h(\bar y_j)+\lambda_j u(\bar y_j)=0\quad(1\le j\le b)
\tag{2}
\]

admit a unique `u` for a given `h` exactly when

\[
h(w)=0,\qquad
w=\sum_{j=1}^{b}\frac{\gamma_j}{\lambda_j}\bar y_j.
\tag{3}
\]

This follows by applying the unique relation (1) to the required
values `u(bar y_j)=h(bar y_j)/lambda_j`. Moreover `w` varies
dominantly in `B'` as the nonzero, pairwise distinct `lambda_j`
vary. Indeed the map from the reciprocal slopes to `w` is a
surjective linear map from `C^b` to `B'`, restricted to a dense
open subset. Thus (3) is one **actual** rank-one compatibility
condition, with a generally varying second factor; it is not a
fabricated independent quotient condition.

## 3. The supported common-factor construction

Choose bases `u_0,u_1` of `U` and `v_0,v_1` of `V`. Fix

\[
x_\alpha=u_0+v_0,
\quad x^U_j=u_0+\lambda_j u_1\ (1\le j\le b),
\quad x^V_l=v_0+\mu_l v_1\ (1\le l\le b+1).
\tag{4}
\]

All slopes in each list are nonzero and pairwise distinct. Their
long B factors, denoted `y^U_j,y^V_l,y_alpha`, remain free. We use
the nonempty open where the U factors form a basis of `B`, every
`b` V factors are independent, and the U projections modulo
`y_alpha` satisfy (1).

Split only the C factor:

\[
C=\bigoplus_{j=1}^{b+1} C_j,\qquad
C_j=\langle e_{j,0},e_{j,1}\rangle.
\tag{5}
\]

In every cell put exactly `s` of the actual labels as follows.

| Cell | First marked label | Second marked label | Other labels |
|---|---|---|---|
| `1<=j<=b` | U label `j`, `z=e_(j,0)` | V label `j`, `z=e_(j,1)` | `s-2` first-arm-only labels, `z=e_(j,0)+e_(j,1)` |
| `j=b+1` | V label `b+1`, `z=e_(j,0)` | Mixed label `alpha`, `z=e_(j,1)` | `s-2` first-arm-only labels, `z=e_(j,0)+e_(j,1)` |

All additional B factors `y_(j,h)`, `1<=h<=s-2`, are free.
The total number of labels is exactly `(b+1)s=r`. The pure labels
number `b+(b+1)`, the mixed label is a single additional actual
label, and all other labels are the prescribed first-only labels.

The C long arms of all full labels impose the same columnwise
annihilation of

\[
P=P_U+P_V+\langle (u_0+v_0)\otimes y_\alpha\rangle,
\quad
P_U=\langle x^U_j\otimes y^U_j\rangle_{j=1}^b,
\quad
P_V=\langle x^V_l\otimes y^V_l\rangle_{l=1}^{b+1}.
\tag{6}
\]

All remaining first and B long arms are supported in their own
two-column cell. Thus the full conormal is a direct sum of its
cell conormals, although the common conditions (6) are shared.
We show each cell has dimension one on a common nonempty open.

## 4. Every ordinary cell leaves exactly one dimension

Fix `j<=b`, and write the two column covectors as
`Q_0,Q_1 in (U^* direct-sum V^*) tensor B^*`.

The own U B-arm at column zero forces its U component to be
`w_j tensor ell`, where `w_j(x^U_j)=0`. The other U equations
in (6) give `ell(y^U_k)=0` for `k!=j`, because all slopes are
distinct. Its own first arm also gives `ell(y^U_j)=0`. The U
factors form a basis, so **the U part of Q_0 vanishes**.

Similarly the V B-arm at column one makes the V component a
line covector times `ell`. The other `b` V points in (6) span
`B`, so **the V part of Q_1 vanishes**. This conclusion does
not require any independence of evaluation images.

The remaining V covector in column zero annihilates `P_V`,
vanishes at `y^U_j`, and, by the shared mixed C-arm in (6),
satisfies its `v_0` component evaluated at `y_alpha` equal to
zero. Each additional radial label in the cell evaluates this
V column alone, because column one's V part is zero. Therefore
the V part is precisely the annihilator of

\[
P_V+V\otimes Y^V_j+\langle v_0\otimes y_\alpha\rangle,
\qquad
Y^V_j=\langle y^U_j,y_{j,1},\ldots,y_{j,s-2}\rangle.
\tag{7}
\]

Here `dim Y^V_j=s-1`. In the quotient `B/Y^V_j` of dimension
`s+1`, there are `b+1` generic actual V rank-one pairs and the
one fixed-first-direction pair, for a total of
`b+2=2(s+1)`. Section 2.1 shows that (7) fills `V tensor B`.
Thus this V part vanishes.

The remaining U part in column one is analogously the annihilator
of

\[
P_U+U\otimes Y^U_j+\langle u_0\otimes y_\alpha\rangle,
\qquad
Y^U_j=\langle y^V_j,y_{j,1},\ldots,y_{j,s-2}\rangle.
\tag{8}
\]

The quotient again has dimension `s+1`, but now the rank-one
list has `b+1=2(s+1)-1` members. Its annihilator has exactly
dimension one by Section 2.1. Hence the entire ordinary cell
has exactly one conormal dimension.

For each of (7) and (8), the quotient-defining B factors belong
to labels outside the corresponding `P_V` or `P_U` list.
Consequently these generic-span assertions pull back from actual
freely varying factors; they do not identify unrelated generic
quotients by assumption.

## 5. The final cell and the actual compatibility vector

Put `y_*=y_alpha`, and let `y_beta=y^V_(b+1)` denote the extra
pure V label. The V part of column zero vanishes by its own
B-arm and the other `b` V points, just as in Section 4.
Write its remaining U part as `(F,G)`.

At column one, the mixed B-arm imposes that the `u_0` and
`v_0` row covectors sum to zero. The *same mixed point's*
first arm forces each of its four row covectors to vanish on
`y_*`. Thus column one has exactly the form

\[
Q_1=(-h,u,h,v),\qquad h,u,v\in(B')^*,\quad B'=B/\langle y_*\rangle.
\tag{9}
\]

The U equations from (6) are (2), using the projected actual U
factors. They determine `u` uniquely from `h`, subject only to
the actual condition `h(w)=0` in (3). The V equations from
(6) are

\[
h(\bar y^V_l)+\mu_l v(\bar y^V_l)=0\quad(1\le l\le b+1).
\tag{10}
\]

Since column zero has no V part, the V component of every
additional radial evaluation in the final cell tests `(h,v)`
alone. It forces both covectors to vanish on all projected
`y_(b+1,h)`, `1<=h<=s-2`. Quotienting by these directions
leaves

\[
\dim\left(B'/\langle\bar y_{b+1,1},\ldots,
\bar y_{b+1,s-2}\rangle\right)
=(b-1)-(s-2)=s+1.
\tag{11}
\]

On this quotient, (10) contributes `b+1` actual rank-one
conditions, and `h(w)=0` contributes the actual additional
condition with fixed first factor `v_0`. By Section 2.2, `w`
can be generally varied by the U slopes while the V points and
these external B factors remain independent. Section 2.1
therefore shows that these `b+2=2(s+1)` conditions span the
entire two-by-`(s+1)` quotient. It follows that

\[
h=v=0,\qquad u=0.
\tag{12}
\]

This kills the entire mixed column. It uses all its own first,
B, and C arms with their original shared `y_alpha,z_alpha`.

After (12), the U components of the external radial equations
evaluate `(F,G)` in column zero alone. That column is the
annihilator of

\[
P_U+U\otimes\langle y_\beta,y_{b+1,1},\ldots,
y_{b+1,s-2}\rangle+\langle u_0\otimes y_*\rangle.
\tag{13}
\]

Exactly as in (8), (13) has a one-dimensional annihilator.
Hence the final cell also has exactly one conormal dimension.

## 6. Simultaneity, exact rank, and the two complementary images

The entire construction lives in one irreducible actual parameter
space: all displayed B vectors and all U and V slopes, with the
C factors fixed as in the table. The basis, full-spark, distinct
slope, quotient-dimension, and maximal-minor conditions used above
are nonempty open conditions on this same space.

For ordinary cells, nonvanishing follows from the independent
projection argument after (8). For the final cell it follows from
the dominant compatibility-vector map of Section 2.2 and the
independent V factors. Clearing the nonzero slope and coordinate
denominators makes the finitely many required conditions nonzero
polynomials. Their product is nonzero. Thus one tuple of the
**same r actual labels** satisfies all cell conditions at once.

Every cell then has conormal dimension one, so the final conormal
dimension is `b+1`. This attains the universal lower bound in
Section 1 and proves the theorem. It also forces the partial
conormal before the mixed long arms to have dimension exactly
`4b+1`: each group has its already established minimum, and the
single mixed label can add at most `3b` dimensions.

Let `K_U,K'_V` denote those two partial conormals, of dimensions
`3b,b+1`. The joint mixed evaluation has rank `3b`. Promotion
of the mixed label in the U group alone leaves conormal dimension
at least `b+1`, so its image rank is at most `2b-1`. The V
image has rank at most `b+1`. Their joint rank attains the sum
of these upper bounds, so both individual bounds are attained
and their intersection is zero. This proves one orientation of
the exact complementary-image condition (25). Interchanging the
two pair roles proves its other orientation as a separate
nonempty open condition.

## 7. Consequence for the original fixed-axis family

Return to `a=b=2s>=6`, `c=2b+2`, with `s` two-dimensional
first-axis blocks. Use `b` pure own labels per block and `s`
mixed labels, each supported in the two adjacent blocks of a
cycle. The total count is `sb+s=s(b+1)=r`.

For each instance of condition (25), one neighboring mixed
label is promoted in the second block. Its local first-factor
component, the pure vectors in the two blocks, both components
of the shared mixed vector, and all `r` long-factor pairs are
free projections of the global supported parameter space.
The nonzero local minor just proved therefore pulls back
nontrivially. The unused first components of other labels do
not enter it. Taking the product over both orientations and
all cycle edges, together with the established single- and
double-promotion minors, gives simultaneous actual conditions.

The already proved cycle scalar lemma then rescales one actual
mixed first-factor component to avoid the roots of
`det(I-lambda T)` and produces a full original tangent span.
Combined with the preceding allocation lower bound, the exact
minimum number of mixed labels in this fixed-smallest-axis
one/two-block model is therefore

\[
\boxed{k_{\min}=s=a/2.}
\tag{14}
\]

This supplies the missing actual geometric implication for the
specified control family. The family's expected generic rank
was already known, directly from splitting its longest axis;
no additional Friedland format or universal mixed-map theorem
is claimed. The new conclusion concerns the original fixed
axis and the shared mixed-label construction at its sharp
necessary count.

## Verification and scope

The proof above is uniform in the integer `s>=3`. A compact
literal-matrix verifier reconstructs the supported factors in
the table, includes all `r` actual first arms, and compares the
partial and final ranks. Its finite checks are controls of the
construction, not the basis for extrapolating in `b`.

Executed `OPENBLAS_NUM_THREADS=1 python verify.py`. The same fixed
integer factors were used at primes 1009 and 1013, without rank
retries. For `b=6`, the cell system has partial rank 311 and final
rank 329 in ambient dimension 336; for `b=8`, the corresponding
ranks are 543 and 567 in dimension 576. Thus the mixed increments
are respectively 18 and 24, with final coranks 7 and 9.

Independent actual cycle fixtures use first vectors with exactly
the prescribed pair/cycle supports and unrestricted shared long
factors. At each prime, every local conormal has dimension `3b`,
every single promotion has rank `2b-1`, every double promotion is
injective, and all complementary-image ranks in both orientations
are `3b`. A component scalar fixed to 2 before rank testing gives
full original Jacobian ranks 504/504 and 1152/1152 for `b=6,8`.
There are four cell controls and four cycle controls in total.
The script saves only small rank records and integer-factor hashes.

No geometric Lean proof or official submission is part of
this contribution. The dependency is the retained exact local
pair theorem plus the preceding proved cycle scalar lemma;
the actual complementary-image step is established here.
