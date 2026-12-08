# Actual three-slice interpolation in both nonzero residue classes

2026-12-08. Work over the complex numbers. This is an actual-factor
partial-tangent construction, with a proved uniform reduction to
explicit finite bases. Its dimension conclusions are applications of
the Abo–Ottaviani–Peterson partial-secant method; no literature-priority
claim is made. The original general square Friedland conjecture remains
open.

## 1. Definition and theorem

Let `dim A=3`, `dim B=b`, and `dim C=c`. For `t` actual marked
triples `(x_i,y_i,z_i)` and `E` additional actual pairs `(u_e,v_e)`,
consider the span

\[
\mathcal T=
\sum_{i=1}^t\left(
A\otimes y_i\otimes z_i+
x_i\otimes B\otimes z_i+
x_i\otimes y_i\otimes C\right)
+\sum_{e=1}^E A\otimes u_e\otimes v_e.
\tag{1}
\]

Write `f_3(b,c,t,E)` for its generic conormal dimension, equivalently
`3bc−dim T` at generic actual factors. A full marked tangent has
dimension `b+c+1`; an additional A-only arm has dimension three.
Consequently

\[
f_3(b,c,t,E)\ge[3bc-t(b+c+1)-3E]_+.
\tag{2}
\]

**Theorem R.** For every

\[
s\in\{1,2\},\qquad n\ge2,\qquad t=3n+s,
\qquad b,c\ge2n+s+2,
\tag{3}
\]

and every integer `E≥0`, the actual generic dimension is

\[
\boxed{
f_3(b,c,3n+s,E)
=[3bc-(3n+s)(b+c+1)-3E]_+.
}
\tag{4}
\]

There is no upper bound on `n`, `b`, `c`, or `E`, and no condition
`t≤b` or `t≤c`. In particular, the theorem includes the region where
both marked long-factor lists are dependent.

The earlier multiple-of-three theorem remains a separate, stronger
boundary statement: for `s=0`, it requires only `n≥1` and `b,c≥2n`.
We do not extend (4) to arbitrary smaller widths or to `n=1`.

## 2. Fixed inputs and their scopes

The proof uses the following actual partial-tangent results. All first
and second factors in each input are independent actual variables; they
are shared when inputs are subsequently glued.

### A. The 4/5-mark anchor

Put `τ=3+s` and choose

\[
c_A\in\{s+2,s+3,s+4\}.
\]

In dimensions `(3,b,c_A)`, use `τ` full marks and `t−τ=3n−3`
additional C-only pairs. Its own third vectors are a projective frame
if `c_A=τ−1`, and the first `τ` coordinate vectors if `c_A≥τ`.
The anchor theorem gives, for every probe count, the expected conormal
starting from

\[
D_A=c_A(3b-t)-\tau(b+1).
\tag{5}
\]

This is `ANCHOR_UNIFORM_PROOF.md`, final SHA256
`4980ecaefc422d41b8d68720ce5dbc44237942cf05720748a7e991fd014c8ce1`.
It uses 54 explicitly indexed finite anchor bases, exact ranks at both
`floor(D_A/3)` and `ceil(D_A/3)`, and two proved perfect growth
operations. It preserves the same actual first/third pairs in every
growth step. No extrapolation from a bounded range is used.

### P. Three C2 packets pooled together

In C dimension six, split into three two-dimensional summands and
place three own full marks in each, at third vectors `(c_0,c_1,c_0+c_1)`.
The other `t−9` actual pairs give C-only arms. If `n≥3` and
`b≥2n+s+1`, write `H=b−(2n+s+1)`. The initial conormal is

\[
D_P=3s+9H=9b-6t-9,
\tag{6}
\]

and `D_P/3=s+3H` actual probes fill it, with every prefix exact.
The same extra pair list is used by all three C2 packets; the proof
does not pool unrelated normal matrices.

This is Lemma P, Section 2 of
`../residue_pooling_continuation/POOLING_AND_GROWTH.md`, SHA256
`9d0a81d1360dc2787af75d9df7e344176224a5fc011c37264d91cffcf3504854`.
Its two constant actual bases have dimensions `(3,8,6)` and `(3,9,6)`.
They are extended by exact two-column cross blocks and dummy lines,
with common nonempty opens in the shared pair factors.

### T. One ordinary C3 packet

In C dimension three, take three full marks whose third factors form
a basis, and `t−3` actual C-only pairs. For `b≥2n+3` its conormal
starts at

\[
D_T=3(2b-t-1),
\tag{7}
\]

and `2b−t−1` actual probes fill it, with every prefix exact.
This is Lemma T, Section 4 of the same frozen pooling/growth source.
It uses the known perfect AOP small cases, actual B2 growth blocks,
and actual dummy-line evaluations. It applies under (3).

### F. A free C3 block

A third-factor summand of dimension three containing no full marks
receives all `t` actual C-only pairs. The `3b−t` additional A-only
probes fill it exactly, with every prefix exact, whenever the present
width bounds hold. Its initial conormal is

\[
D_F=3(3b-t).
\tag{8}
\]

Section 5 of the frozen pooling/growth source proves this using the
retained exact two-arm theorem F061. There is also a direct small-case
proof for the present parameters. Split B into a three-dimensional
summand and `b−3` lines. On B3 allocate `3+s` C-only pairs and
`6−s` A-only probes. This is the perfect AOP leaf

\[
T(2,2,2;0;6-s,0,3+s),
\]

which is a permutation of `T(2,2,2;0;0,4,5)` and is true by
Proposition 3.17. On `n−1` further lines put three C-only pairs
with independent first factors, filling their entire 3-by-3 blocks.
On the remaining `b−n−2` lines put three A-only probes with
independent third factors, also filling their entire blocks. These
counts are nonnegative because `b≥2n+s+2` and `n≥2`. The totals are

\[
(3+s)+3(n-1)=t,\qquad
(6-s)+3(b-n-2)=3b-t.
\]

All pairs and probes are actual. The full-rank condition is therefore
a nonempty open in the unrestricted list of the `t` marked pair
variables, as required for the later common-factor intersection.
The count is perfect, so the own dimension and all probe prefixes
are exact.

## 3. A third-factor decomposition for every c

Choose the unique `c_A∈{s+2,s+3,s+4}` with `c_A≡c mod 3`.
Set

\[
L=c_A+3(n-1),\qquad q=\frac{c-L}{3}\in\mathbb Z.
\tag{9}
\]

If `q≥0`, set

\[
a_2=0,\qquad a_3=n-1,\qquad F=q.
\]

If `q<0`, set

\[
a_2=-3q=L-c,\qquad a_3=n-1-a_2,\qquad F=0.
\tag{10}
\]

In the second case `a_2` is a positive multiple of three. Moreover,

\[
a_2\le(s+4)+3n-3-(2n+s+2)=n-1,
\]

so all counts are nonnegative. In both cases

\[
a_2+a_3=n-1,
\qquad c=c_A+2a_2+3a_3+3F,
\qquad 3\mid a_2.
\tag{11}
\]

Split C into one anchor summand of dimension `c_A`, `a_2`
two-dimensional marked packets, `a_3` three-dimensional marked
packets, and `F` free three-dimensional summands. Put `τ` own labels
in the anchor and three own labels in every marked packet. This uses

\[
\tau+3(a_2+a_3)=3+s+3(n-1)=t
\]

labels exactly. Their third vectors have the fixed patterns of
Section 2. Group the C2 packets by threes; this is possible because
`3|a_2`. There are `G=a_2/3` six-dimensional pooled blocks.

Whenever a pooled block occurs, `a_2≥3`, hence `n−1≥3` and
`n≥4`. Thus Lemma P's hypothesis `n≥3` is automatic. Its B-width
condition is weaker than (3). No pooling lemma is needed when
`a_2=0`.

This construction treats all large C widths, including `c>t`, by
the free C3 summands in (9). It does not assume that the marked
third vectors are independent.

## 4. Exact local systems in the original conormal

For the chosen splitting, write the full conormal tensor as a sum
of components on the anchor, the pooled six-dimensional blocks,
the ordinary C3 blocks, and the free C3 blocks.

For a marked label belonging to one of these blocks, its A and B
arms impose their equations only on that block, because its third
vector is supported there. Its C arm has an independently varying
third direction in every summand, so it imposes the same actual
pair equation `x_i⊗y_i⊗C_J` on every other block `J`.
Consequently the original own conormal is exactly the direct sum
of the local systems in Section 2:

- the anchor has `τ` full marks and `t−τ` C-only pairs;
- a pooled C6 block has nine full marks and `t−9` C-only pairs;
- an ordinary C3 block has three full marks and `t−3` C-only pairs;
- a free C3 block has all `t` C-only pairs and no full marks.

Within a pooled block, the nine full third vectors still have their
three dependent C2 patterns. Its internal cross equations are part
of Lemma P, not omitted from this direct-sum statement.

Choose each additional A-only probe with third factor supported in
one of these blocks. Such a probe evaluates only that block's
conormal, and has the form `A⊗u⊗v` in the original tensor space.
In a pooled C6 block its third factor may involve all three C2
summands, exactly as allowed in Lemma P.

## 5. Why all local witnesses use one tuple of actual marked pairs

After fixing the third-factor patterns, let the global pair parameter
space contain every `x_i∈A` and `y_i∈B`, for `1≤i≤t`, together
with the private second/third factors of the supported probes.
It is an irreducible affine product.

For any one local block, its full-mark pairs are the corresponding
subset of this one list, and its C-only pairs are the complementary
subset. The projection of the global parameter space onto that local
parameter space is surjective: no two different pair labels have
been identified. All first-factor and B-factor coordinates remain
free. In particular, the extra pair list shared by several pooled
C2 blocks is the actual same list, not independently regenerated
rows.

The finite certificates and the symbolic constructions prove that
the required local minors are nonzero polynomials on their local
parameter spaces with the prescribed third patterns. Pull them
back to the global space. Since each pullback is nonzero and the
coordinate ring is an integral domain, their finite product is
nonzero. This gives a common actual marked-pair tuple satisfying
all the local conditions, along with the supported probes.

The factor restrictions used to exhibit a particular certificate,
such as a conic specialization of first factors in one finite base,
are not imposed on this global parameter space. A single witness
establishes a nonzero minor on the unrestricted space; the open
intersection is taken there. Requiring all factors to be nonzero
is another open condition and can be included.

Thus no assertion that unrelated abstract normal spaces are
generically independent is required. The construction acts on the
literal conormal of (1).

## 6. The signed dimension sum and every probe count

If a local block has C width `c_J` and `k_J` full own labels, its
dimension-count conormal is

\[
D_J=3bc_J-k_J(b+c_J+1)-(t-k_J)c_J
=c_J(3b-t)-k_J(b+1).
\tag{12}
\]

Equations (5)–(8) are precisely these values. They are nonnegative
under (3), and the cited inputs attain them. For the anchor,
nonnegativity also follows directly from its finite reduction;
at the smallest B width and `c_A=s+2` its value is
`sn+(s+1)(s+3)>0`, and increasing either permitted width increases
it. The other three block types have manifestly positive counts.

Since the C widths sum to `c` and the own-label counts sum to `t`,

\[
\begin{aligned}
D_A+G D_P+a_3D_T+F D_F
&=c(3b-t)-t(b+1)\\
&=3bc-t(b+c+1)=D.
\end{aligned}
\tag{13}
\]

Every term except the single anchor is divisible by three, and
comes with a perfect probe sequence. Fill those blocks first, in
any order, and place the anchor's probe sequence last. Until the
final anchor remainder, every probe gains three independent
conditions on the direct sum. The anchor's separately certified
floor and ceiling thresholds handle the last `D mod 3` conditions
without an unjustified rounding step. Therefore every prefix of
the assembled sequence has rank

\[
\min(3E,D)
\]

on the own conormal. After complete filling, any further probes
may be added.

This yields an actual specialization attaining (2) for every E.
Its nonzero maximal minors imply the same maximal rank at generic
unrestricted triples and probes; the universal dimension bound
precludes a larger rank. This proves Theorem R.

## 7. Range of the new input at the original critical square

This section checks the local-input hypotheses. It does not assert
that all first-factor blocks can be assigned enough distinct own
labels at the critical total.

Let integers `a,m` satisfy `9≤a≤m`, and define

\[
r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,
\qquad H=m^2-r,\qquad h=m-1,
\qquad t_* =\left\lceil\frac{3H}{2h}\right\rceil.
\tag{14}
\]

First,

\[
r\ge\left\lceil\frac{10m-1}{3}\right\rceil.
\tag{15}
\]

For `m≥10`, the unrounded critical expression increases with `a`,
and the comparison at `a=9` has positive numerator

\[
27m^2-(10m-1)(2m+7)=7m^2-68m+7>0.
\]

For `m=9`, necessarily `a=9`, and `r=30`, which also satisfies
(15). On the other hand, `a≤m` gives

\[
r<\frac{m^3}{3m-2}+1<\frac{m^2+2m}{3},
\tag{16}
\]

because the difference between the last expression and
`m^3/(3m−2)` is `4m(m−1)/(3(3m−2))>1` for `m≥9`.
Equation (16) implies `H>2m(m−1)/3`, hence

\[
t_*>m\ge9.
\tag{17}
\]

Using (15),

\[
t_*\le
\left\lceil\frac32m-\frac72-\frac3{m-1}\right\rceil.
\tag{18}
\]

If `m=2k`, this gives `t_*≤3k−3`. If `m=2k+1`, it gives
`t_*≤3k−2`. Write `t_*=3n+s`, with `s∈{0,1,2}`.
For `s=1,2`, (17) gives `n≥3`; the two parity bounds in (18)
give

\[
m\ge2n+s+2.
\tag{19}
\]

For `s=0`, they give the weaker required inequality `m≥2n`.
Thus Theorem R or the retained multiple-of-three theorem supplies
the exact local formula at the minimal critical triple own count
for every parameter in (14), with no residual congruence gap.
The same bounds show `r>t_*`, so `E=r−t_*` is an allowed probe count.
At that count the exact formula gives

\[
f_3(m,m,t_*,r-t_*)
=[3H-2h t_*]_+=0.
\tag{20}
\]

Equation (20) is a uniformly saturated **single triple receiver**.
To infer a full original first-factor decomposition, one still needs
an admissible assignment of own labels to all used pair/triple groups,
or a proved recovery mechanism for any remaining corank. Those
global obligations are not replaced by (20). In particular, this
paper does not claim the full Friedland conjecture.

## 8. Provenance and limits

The multiple-of-three dependency is
`Friedland/Research/2026-12-08/dependent-receivers-and-staircase-packets/dependent/GENERAL_MULTIPLE_THREE.md`,
SHA256 `86a473b834d865789252cf0966f9dcc45038aeac59b5df6cd878d94d748fdfdd`.
Its exact stated range differs from (3), as explained in Section 1.

The two new companion proofs are pinned in Section 2. Their finite
certificates keep initial failures and explicit corrections. The
selected nonzero minors certify specific finite bases; all unbounded
quantifiers in this paper are supplied by the written growth,
decomposition, and nonempty-open arguments. The proofs are not
geometrically formalized in Lean, and no official acceptance is
asserted.

The small-anchor obstruction at `(3,5,3)`, four own marks and three
A-only probes, is separately recorded in `NEGATIVE_SEED_SCOPE.md`.
It is not an input to this theorem. Known low-width defective cases,
including the odd square Strassen boundary, are not swept into (3).

Primary source: H. Abo, G. Ottaviani, C. Peterson, *Induction for secant
varieties of Segre varieties*, Trans. Amer. Math. Soc. 361 (2009),
767–792, arXiv:math/0607191v3, Definition 3.2, Theorems 3.4–3.5,
Proposition 3.17. https://arxiv.org/html/math/0607191v3
