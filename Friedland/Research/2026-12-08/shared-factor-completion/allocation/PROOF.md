# Exact first-axis one/two-dimensional allocation and an unbounded mixed-label obstruction

2026-12-08. Paper-level consequences of the retained exact local pair theorem;
not a proof of the full Friedland conjecture and not a geometric Lean proof.
All points below are actual common-factor points, with the same total number
of labels as in the original tangent map. No independent quotient-genericity
assumption is made.

## 1. Scope and prior results

Work over the complex numbers. Put

\[
3\le a\le b\le c\le(a-1)(b-1),\quad
D=a+b+c-2,\quad r=\left\lceil\frac{abc}{D}\right\rceil,
\quad L=b+c-2,\quad H=bc-r.
\tag{1}
\]

Let `A,B,C` have dimensions `a,b,c`. A point is a triple
`(x_l,y_l,z_l)` and its tangent contribution is

\[
A\otimes y_l\otimes z_l+
x_l\otimes B\otimes z_l+
x_l\otimes y_l\otimes C.
\tag{2}
\]

We study the restriction in which the first space is a direct sum of
one- and two-dimensional blocks, and each first factor belongs to one
block. The long factors remain arbitrary and shared across all tests.
This is a restricted construction class, not the unrestricted original
parameter space. An arbitrary direct-sum decomposition is equivalent to
a coordinate one by an invertible change of basis.

The exact local pair conormal formula and the simultaneous-minor argument
are prior results in
[exact-pair-rectangular/PROOF.md](../../../2026-12-07/exact-pair-rectangular/PROOF.md).
Perfect-budget divisibility and a necessary mixed-label budget already
occur in Sections 4 and 6 of
[critical_rounding_continuation/PROOF.md](../../all-residue-receivers-and-critical-rounding/critical_rounding_continuation/PROOF.md).
The contribution here is their exact optimization for *all* one/two block
allocations in ordered critical rectangles, an if-and-only-if perfect
classification including overmarking, and a sharp numerical mixed-label
threshold on an infinite already-solved family. Local rank formulas,
divisibility alone, and dimension-counting alone are not claimed as new.

The old complete two-arm theorem has independent marked and dummy labels;
see [euclidean-pole-two-arm/PROOF.md](../../../2026-12-03/euclidean-pole-two-arm/PROOF.md).
Its independent-label conclusion cannot be substituted for (2). The
results below identify exactly how far this particular direct-sum repair
can go while preserving the original labels.

The critical inequalities imply `D<=ab-1`, hence `r>=c+1`. Also `L>=a`,
so `r<=ceil(bc/2)<bc`. In particular

\[
c<r<bc,\qquad H>0.
\tag{3}
\]

## 2. Exact local ranks and simultaneous actual factors

For `d=1,2`, write `F_d(t;r)` for the generic conormal dimension in
`C^d tensor B tensor C` with `t` own full tangent labels and `r-t`
additional first-arm-only labels. All factors in this definition are
actual factor vectors. Write `[u]_+=max(u,0)`.

For a singleton the exact formula is

\[
F_1(t;r)=\big[(b-t)_+(c-t)_+-(r-t)\big]_+.
\tag{4}
\]

Indeed the own long arms leave `(B/Y) tensor (C/Z)`, where the own
`y,z` span dimensions `min(t,b),min(t,c)`. Each remaining first arm
projects to one decomposable vector in this quotient. Coordinate
vectors witness maximal independent evaluations until it is filled.

For a pair put `E=r-t`. The retained exact theorem is

\[
F_2(t;r)=
\begin{cases}
2[bc-E]_+,&t=0,\\
[(b-1)(c-1)-E]_+ +[bc-1-E]_+,&t=1,\\
[2bc-t(b+c)-2E]_+,&2\le t\le b,\\
[(2b-t)(c-t)-2E]_+,&b<t<\min(c,2b),\ 2b-t\ge2,\\
[c-t-E]_+,&b<t<\min(c,2b),\ 2b-t=1,\\
0,&t\ge\min(c,2b).
\end{cases}
\tag{5}
\]

Overlapping endpoints agree. The exceptional one-dimensional surviving
row in the penultimate line must not be replaced by the preceding
two-condition-per-evaluation formula. Formula (5) is used here with its
proved actual-factor meaning, not merely its expected dimension count.

For completeness, its principal geometry is as follows. For `2<=t<=b`,
choose own factors `((1,lambda_i),e_i,e_i)` with distinct slopes. Own
long arms kill the marked square; the remaining marked-row and
marked-column strips have one-dimensional, pairwise distinct first
covector directions, while the unmarked core has two. External actual
rank-one evaluations kill two dimensions at a time by coordinate core
evaluations and cyclic two-column strip evaluations, with a possible
last single condition. For `b<t<c`, all marked columns vanish and the
unmarked columns take values in the `(2b-t)`-dimensional annihilator of
the own `x_i tensor y_i`. The same strip construction applies when this
dimension is at least two; dimension one gives the exceptional line of
(5). The cited prior proof supplies the ordered evaluation construction
for every external count, including zero and one own marks.

Now fix a direct-sum partition `A=sum_i A_i`, `dim A_i=d_i in {1,2}`,
and label sets `I_i` with sizes `t_i`, `sum_i t_i=r`. All first arms
together are `A tensor S`, where `S=span_l(y_l tensor z_l)`. The long
arms from labels in `I_i` lie in `A_i tensor B tensor C`. Consequently
the output is a direct sum of local spans and its generic conormal
dimension is exactly

\[
\boxed{\sum_i F_{d_i}(t_i;r).}
\tag{6}
\]

Here is the simultaneous-factor justification. The common parameter
space is the irreducible affine product of each own first vector in its
prescribed block and all actual `y_l,z_l`. For a fixed block, the map
from this product to its local factors (own first vectors and every
long pair) is surjective. A nonzero local maximal minor therefore pulls
back to a nonzero polynomial in the common parameter ring. The finite
product of these polynomials is nonzero. Its nonvanishing provides
*one and the same tuple of actual factors* attaining all local generic
ranks. Conversely, each local rank is bounded by its maximum. This
proves both directions of (6), including the upper bound at special
factor choices. It does not assert independence of any omitted mixed
long arms.

For fixed `r`, both `F_d(t;r)` are nonincreasing in `t`. To see this
geometrically, promote one existing first-arm-only label to a full own
label. Its first arm stays unchanged and its two long arms are added.
Maximal rank cannot decrease; the parameters of the promoted first
vector can be chosen freely.

## 3. Exact optimal one/two block saturation cost

Define integer thresholds without approximation:

\[
\tau_d=\min\{t\in\{0,\ldots,r\}:F_d(t;r)=0\},\qquad d=1,2.
\tag{7}
\]

They exist because of (3); `tau_1<=b` and
`2<=tau_2<=min(c,2b)`. These exact definitions are sufficient for every
result below. Closed forms, useful for implementation, are

\[
\tau_1=\left\lceil\frac{b+c-1-
\sqrt{(b+c-1)^2-4H}}2\right\rceil.
\tag{8}
\]

Put `q=ceil(2H/L)`. Then

\[
\tau_2=
\begin{cases}
\max(2,q),&q\le b,\\
\displaystyle\left\lceil\frac{2b+c-2-
\sqrt{(2b+c-2)^2-8H}}2\right\rceil,&q>b.
\end{cases}
\tag{9}
\]

To verify the second branch, the applicable polynomial is
`Q(t)=t^2-(2b+c-2)t+2H`. It is positive at `b` and nonpositive at
`min(c,2b-1)`: at `c` its value is `2(c-r)`; at `2b-1` its value is
`c+2b-1-2r`. Thus its first integer zero-or-negative argument is in
the stated overmarked range. If the endpoint has `2b-t=1`, (3) gives
`c-r<0`, so the exceptional line of (5) is already zero and does not
alter the zero threshold. Formula (8) follows from
`F_1(t;r)=[H-(b+c-1)t+t^2]_+` up to its first zero.

Crucially,

\[
\tau_2\le2\tau_1.
\tag{10}
\]

If `2tau_1>=r`, this follows from `tau_2<=r`. Otherwise split a
two-dimensional first space into two lines and assign `tau_1` own
labels to each, with the remaining `r-2tau_1` labels first-arm-only.
Both singleton systems saturate simultaneously by the common-factor
argument of Section 2. Their direct sum is an admissible two-dimensional
system with `2tau_1` own full labels. Hence that many labels suffice
for a pair. This proof uses actual factor choices.

**Theorem 1 (exact allocation criterion).** Some original `r`-point
full tangent witness whose first factors are pure in one/two-dimensional
direct-sum blocks exists if and only if

\[
\boxed{C_{12}:=\left\lfloor\frac a2\right\rfloor\tau_2
 +(a\bmod2)\tau_1\le r.}
\tag{11}
\]

Proof. A partition with `s` pairs and `a-2s` singletons must allocate
at least `s tau_2+(a-2s)tau_1` own labels, by (6) and (7). Conversely,
if this many labels are available, allocate the respective thresholds
and distribute all remaining labels arbitrarily among the blocks.
Monotonicity and (6) prove sufficiency. By (10), the minimum cost is
attained at `s=floor(a/2)`, giving (11). Thus arbitrary unequal
allocations and arbitrary numbers of singleton blocks cannot improve
this criterion. In particular, multiplying nonzero local minors is a
valid repair of common-factor simultaneity exactly where the actual
point budget passes (11).

## 4. Complete classification at a perfect budget

Assume additionally `rD=abc`.

**Theorem 2.** In the domain (1), a pure one/two block full tangent
witness exists if and only if

\[
\boxed{a\text{ is even},\qquad a\mid2r,\qquad c\le a+b-2.}
\tag{12}
\]

Proof. Each block of dimension `d_i` receives at most `d_i r`
first-arm dimensions. Each of its own full labels contributes at most
`L=b+c-2` further dimensions modulo the already counted first arms.
Saturation therefore requires `t_i L>=d_i H`. But perfectness says
`rL=aH`, so summing over blocks forces equality in every block:

\[
t_i=\frac{d_i r}{a}=\frac{d_i bc}{D}.
\tag{13}
\]

For a singleton write `t=bc/D`. The inequality `bc>D` follows from
`bc-D=(b-1)(c-1)-a+1>0`, so `t>1`; also `t<b`. If it is not an
integer, (13) is impossible. If it is an integer, its exact conormal
dimension is

\[
F_1(t;r)=H-tL+t(t-1)=t(t-1)>0.
\tag{14}
\]

Thus no singleton can occur. We must have even `a`, all blocks are
pairs, and their common count `t=2r/a` must be an integer.

For this count, `t>=2`, `t<c`, and `t<=2b-2`. The last inequality
follows from `c<=(a-1)(b-1)<=(a+b-2)(b-1)`. When `t<=b`, the exact
pair conormal is `2H-tL=0`; when `t>b`, the nonexceptional overmarked
line of (5) instead gives

\[
F_2(t;r)=2H-tL+t(t-b)=t(t-b)>0.
\tag{15}
\]

Finally `t<=b` is equivalent to `c<=a+b-2`. These arguments prove
necessity of all three conditions in (12). Under those conditions,
the `a/2` pairs with exactly `t=2r/a` points each saturate by (5) and
the simultaneous minors of Section 2. This proves sufficiency.

The divisibility part is prior perfect-budget rigidity. The last
inequality is a genuine additional obstruction from the *exact*
overmarked pair rank, invisible in naive parameter counts.

### 4.1. Exact optimization when the split axis may be chosen

The axis restriction can also be removed from the allocation test.
For an axis of dimension `d`, let `p<=q` be the other two dimensions
and compute `tau_1(p,q;r),tau_2(p,q;r)` by (7)–(9). Define

\[
C(d;p,q;r)=\lfloor d/2\rfloor\tau_2(p,q;r)
 +(d\bmod2)\tau_1(p,q;r).
\tag{12a}
\]

For all three permutations, `q<r<pq`. Indeed `r>c` was already
proved. Also `D<=ab-1` gives
`ab-abc/D=ab(a+b-2)/D>1`, hence `r<=ab-1<ab<=pq`.
Thus the proof of Theorem 1 applies to every axis. A full witness
pure in one/two-dimensional blocks of *some* tensor factor exists
if and only if

\[
\boxed{\min\{C(a;b,c;r),C(b;a,c;r),C(c;a,b;r)\}\le r.}
\tag{12b}
\]

This is a positive, general common-factor construction wherever the
test succeeds, with no unproved mixed-arm assertion.

At a perfect budget, the corresponding criterion on the chosen axis
is `d` even, `d|2r`, and `q<=d+p-2`. To check that Theorem 2 still
applies, note that `pq>D` and `q<=(d-1)(p-1)` hold for each
permutation. The latter is the original critical condition if `q=c`;
otherwise `d=c>=q` and `(d-1)(p-1)>=2(d-1)>=d>=q`.
These are exactly the facts needed in that proof to rule out
singletons and the exceptional pair endpoint. Therefore (12b) at a
perfect budget is equivalent to

\[
\boxed{
\begin{aligned}
&\bigl(c\text{ even and }c\mid2r\bigr)\\
&\quad\text{or}\quad
\bigl(c\le a+b-2\text{ and }
 [(a\text{ even and }a\mid2r)
  \text{ or }(b\text{ even and }b\mid2r)]\bigr).
\end{aligned}}
\tag{12c}
\]

The longest-axis split automatically satisfies its geometric
inequality `b<=c+a-2`. Failure of the fixed smallest-axis test
(12) alone is therefore not failure of the permutation-optimized
construction.

## 5. Infinite geometric obstruction despite perfect divisibility

Let `b=2s>=6` be even and set

\[
a=b=2s,\qquad c=2b+2=4s+2,\qquad
r=\frac{b(b+1)}2=s(2s+1).
\tag{16}
\]

Then `D=4b`, `rD=abc`, and `c<=(a-1)(b-1)` because
`b^2-4b-1>=0` for `b>=6`. Perfect divisibility holds: `a|2r`.
Nevertheless `c>a+b-2`, so Theorem 2 prohibits every pure one/two
block full witness.

This family is **already solved in the retained research** by the
rank-one-quarter hyperplane theorem in Section 2 of
[reciprocal-rational-grid/PROOF.md](../../reciprocal-rational-grid/PROOF.md):
`b+c-2=3a`, both long dimensions are at least four, and
`r=bc/4`. It is a control family demonstrating a limitation of this
construction, not a new unresolved family or a tensor-rank defect.

There is also a shorter direct proof from the old exact pair theorem:
split the *longest* axis `c=2b+2` into `b+1` pairs, each with
`s=b/2` own labels. The two remaining dimensions are `b,b`, the
point total is `(b+1)s=r`, and every pair has conormal
`[2(b^2-r)-s(2b-2)]_+=0`. The simultaneous-minor argument proves
full rank. This is the first alternative of (12c).
The obstruction below concerns the **original smallest a-axis**,
with this axis held fixed throughout; it does not survive arbitrary
axis choice for this particular control family.

We can determine its failure exactly. For fixed total `r` in (16),
put `f(t)=F_2(t;r)`. Formula (5) reduces to

\[
f(t)=
\begin{cases}
3b(b+1-t),&0\le t\le b,\\
b+1,&t=b+1,\\
0,&b+2\le t\le r.
\end{cases}
\tag{17}
\]

At `b+2`, the overmarked expression equals `4-b<=0`; subsequent
values vanish by monotonicity. At zero and one, both terms in the
corresponding formulas are positive and yield the same affine line.
The consecutive slopes of (17) are
`-3b`, `-(2b-1)`, `-(b+1)`, and `0`, in nondecreasing order.
Thus it is a discrete convex sequence.

Any singleton blocks can be paired and merged, since `a` is even.
Allowing their first factors to range in the merged plane only enlarges
the parameter space and cannot lower the maximum rank. It therefore
suffices to optimize over `s=b/2` pairs. For `sum_i t_i=r=s(b+1)`,
discrete convexity gives

\[
\sum_{i=1}^s f(t_i)\ge s f(b+1)=r,
\tag{18}
\]

with equality at `t_i=b+1`. The elementary exchange proof replaces
two counts differing by at least two by counts one step closer,
never increasing the convex sum, until they are balanced.

**Theorem 3.** In the entire pure one/two block support class for
(16), the maximal original tangent rank is exactly

\[
\boxed{abc-r.}
\tag{19}
\]

The upper bound is universal, including special factor choices.
The balanced-pair common-factor open attains it. The deficiency grows
quadratically with `a`, although the unrestricted original expected
generic rank is already proved for this family.

## 6. A linear, exact numerical mixed-label threshold

Permit `k` exceptional labels with arbitrary first factors in all of
`A`; the remaining `r-k` labels are pure in a one/two block partition.
Count the first arms of *all r* labels and the long arms of the pure
labels before adding the mixed long arms. Each mixed label adds at
most `L=3b` dimensions: its two long arms have dimension at most
`b+c-1`, and their radial line is already in the first-arm span.

The same merging argument reduces the most favorable partial rank to
`s` pairs. Their pure counts sum to `r-k`, so (17) and discrete
convexity compute the *minimum possible* partial conormal exactly:

\[
\boxed{\delta_{\min}(k)=
\begin{cases}
r+(2b-1)k,&0\le k\le s,\\
3bk,&s\le k\le r.
\end{cases}}
\tag{20}
\]

For `0<=k<=s`, the balanced counts consist of `k` copies of `b` and
`s-k` copies of `b+1`. For `k>=s`, all counts can be chosen at most
`b`, where (17) is affine; their sum gives `3bk`. The common-factor
minor argument attains both partial ranks. Arbitrary mixed first
vectors do not affect these first arms or the pure long arms.

Consequently, for `k<s` the original full tangent conormal is at least

\[
\delta_{\min}(k)-kL
=(b+1)(s-k)>0.
\tag{21}
\]

**Theorem 4.** Every full tangent witness for (16) in a model with
one/two-dimensional pure blocks and `k` arbitrary mixed labels must
have

\[
\boxed{k\ge s=a/2.}
\tag{22}
\]

This grows without bound, even though perfect divisibility already
holds. A bounded number of genuinely mixed labels cannot universally
repair the original first-axis one/two-block scheme. The exact
necessary *dimension budget* becomes feasible at `k=s`, with `b`
pure labels per pair and local conormal dimension `3b`. Equality of
that budget does **not** prove that the correlated mixed maps are
surjective. Uniform sufficiency at `k=s` is not established here.

A weaker rank-perturbation bound would only give
`k>=ceil(r/L)=ceil((b+1)/6)`; (20) shows why that estimate loses a
factor close to three. Removing labels from pure groups increases
their residual before the mixed arms are added. The exact optimized
partial calculation must retain that loss.

## 7. A conditional cycle completion with a two-block obligation

The following is a proved linear-algebra reduction. Its additional
actual-factor transversality hypotheses have **not** been proved
uniformly. It is included to make the next geometric obligation
precise, not as a sufficiency claim for Theorem 4.

In (16), take `k=s` and `b` pure points per pair. Let `K_i` be the
partial conormal in pair `i`; on the established common-factor open
it has dimension `n=3b`. Let mixed label `i` have first-factor
components only in pairs `i-1,i`, with cyclic indices. Write `W_i`
for its common long-arm evaluation target
`(B/<y_i>)^* direct-sum (C/<z_i>)^*`, of dimension `n`.
There are actual maps

\[
A_i:K_i\longrightarrow W_i,\qquad
B_i:K_i\longrightarrow W_{i+1}.
\tag{23}
\]

Promotion of either label gives `F_2(b+1;r)=b+1`, and promotion of
both gives `F_2(b+2;r)=0`. Thus the exact local theorem already
proves, on a common open,

\[
\operatorname{rank}A_i=\operatorname{rank}B_i=q=2b-1,
\qquad (A_i,B_i)\text{ injective}.
\tag{24}
\]

**Conditional cycle lemma.** In addition to (24), suppose that at
every shared mixed label the following are direct sums:

\[
\begin{aligned}
W_i&=\operatorname{im}B_{i-1}\ \oplus\ A_i(\ker B_i),\\
W_i&=\operatorname{im}A_i\ \oplus\ B_{i-1}(\ker A_{i-1}).
\end{aligned}
\tag{25}
\]

Then rescaling one actual mixed first-factor component by a suitable
nonzero complex scalar makes the full original tangent map
surjective. In particular these conditions would attain the sharp
necessary count `k=s`.

Proof. Put `U_i=im A_i intersect im B_{i-1}`. Conditions (25) imply
`dim U_i=2q-n=b-2=:e`. The intersection

\[
\operatorname{im}(A_i,B_i)\cap(U_i\oplus U_{i+1})
\tag{26}
\]

has dimension at least `n+2e-2q=e`. Each coordinate projection of
(26) is injective by (25) and (24); thus its dimension is exactly
`e` and it is the graph of an isomorphism `T_i:U_i -> U_{i+1}`.
The full conormal equations are
`A_i v_i+B_{i-1}v_{i-1}=0`. They therefore reduce around the cycle
to `u=(-1)^s T_s ... T_1 u`.

The partial conormals `K_i` depend only on pure first factors and
all radial long pairs, not on the mixed first factors. Rescaling
one mixed first-factor component rescales precisely one incidence
map, while preserving all the subspaces and hypotheses in
(24)–(25). It rescales the cycle product by a nonzero scalar
`lambda`. The polynomial
`det(I-(-1)^s lambda T_s ... T_1)` has constant coefficient one.
A nonzero `lambda` outside its finite root set therefore forces
all `u`, hence all `v_i`, to vanish. This rescaling is an admissible
change of the original point; its first arm is unchanged.

**The remaining two-block geometric statement.** A summand in (25)
has dimensions `(2b-1)+(b+1)=3b`. It asks whether the evaluation
image of one ordinary pair residual `K` of dimension `3b` is
complementary to the evaluation image of a neighboring pair residual
after a *different* mixed label has been promoted, leaving dimension
`b+1`. This is an actual four-dimensional first-space system:
`b,b+1` pure counts, one shared mixed label, and the same total
`r` radial long pairs. The desired joint evaluation rank is `3b`,
equivalently its resulting restricted conormal dimension is `b+1`.
It is not injectivity on the whole `(4b+1)`-dimensional domain.

If this two-block maximal minor is proved nonzero on its actual
parameter space, its two orientations and all cyclic copies coexist
by pulling back and multiplying nonzero minors as in Section 2.
Then the lemma completes the whole cycle without an additional
global nonvanishing conjecture. The old independent-label two-arm
rank theorem and (24) alone do not prove this complementary-image
condition. Full Grassmannian dominance of the two image families is
neither assumed nor needed.

## 8. What remains and verification limits

At `k=s`, the remaining question in this family is whether the actual
mixed long-arm map from `s` labels to the direct sum of `s` local
`3b`-dimensional residuals has a nonzero determinant. Each mixed
label's two long factors are shared by all blocks. Generic-rank
statements for independently chosen quotient maps do not settle this.
Section 7 reduces one cycle construction to the precise two-block
transversality statement (25), which is still unproved. This is a
concrete target for a coupled construction, and more general
formats additionally have the threshold obstructions of Theorems 1–2.

`verify.py` checks exact integer threshold formulas against direct
evaluation of (4)–(5), the perfect classification on a bounded control
range, and (17)–(20) by independent dynamic programming. A small
literal original-Jacobian control over finite fields includes the
balanced `b=6` cases with `k=0,1,2,3`; these can test and attain the
finite rank bounds but cannot prove the uniform mixed sufficiency.
There is no geometric Lean formalization in this contribution.

The proof is general and the computations are regressions. This file
does not assert complete inspection of every historical source, a new
literature priority result, or closure of any remaining Friedland
branch.
