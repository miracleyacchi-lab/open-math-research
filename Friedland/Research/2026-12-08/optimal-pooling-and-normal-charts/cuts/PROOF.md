# Actual tangent cuts, star-quiver determinants, and the missing saturation step

2026-12-08 JST. Independent continuation from `open-math-research` main
`92cfeb06a45f9012445cc0b36f3b261a6b75b287`.

**Scope.** The theorems below hold in arbitrary dimensions under their stated
hypotheses. They identify an obstruction to a proposed proof strategy and an
exact alternate formulation of the actual tangent problem. They do not prove
the unresolved odd square formats. No new scalar-rank coverage or Lean
verification is claimed.

## 0. Historical overlap and precise novelty boundary

The preceding `full-relation-jet-valuation/PROOF.md` gives the actual radial
quotient, the generic subset-rank formula, and necessary support cuts. The
2026-12-05 `slope-torus-ncrank/PROOF.md`, especially Sections 5–6, already gives
the exact maximum shrunk-subspace formula and an all-odd-size cyclic example
with full noncommutative rank but deficient scalar rank. The latter is inherited,
not rediscovered or counted as a new result here.

This note adds (i) a uniform integral feasibility theorem for **all** unrestricted
square support cuts at the dimension-count budget, including the known
exceptional family; (ii) an exact star-quiver and perpendicular-determinant
identification retaining the actual long factors; (iii) a proof that the
tame-quotient saturation theorem cannot automatically apply to any selected
actual square arrangement with first dimension at least five. The remaining
orbit-saturation obligation is stated explicitly, without replacing the
structured Segre image by the ambient space of arbitrary subspace arrangements.

## 1. Actual quotient and notation

Work over an algebraically closed field of characteristic zero. Let
`dim A=a`, `dim B=dim C=m`, and let `r` actual pairs `(y_i,z_i)` have independent
radial products. Put

\[
R=\langle y_i\otimes z_i:1\le i\le r\rangle,
\quad V=(B\otimes C)/R,
\quad H=m^2-r,\quad L=2m-2.
\]

Let `V_i` be the image of `B tensor z_i + y_i tensor C` in `V`.
The original three-arm tangent map is surjective if and only if

\[
 C_x:\bigoplus_i V_i\longrightarrow A\otimes V,
 \qquad (v_i)_i\longmapsto\sum_i x_i\otimes v_i
 \tag{1}
\]

is surjective: the first arms are exactly `A tensor R`.

On a nonempty open set of actual long factors, simultaneously for every
label subset `J` with `k=|J|`,

\[
 \dim\sum_{i\in J}V_i=
 \begin{cases}
 \min\{H,k(2m-k-1)\},&k\le m,\\
 H,&k\ge m.
 \end{cases}                                             \tag{2}
\]

For completeness: when `k<=m`, the selected `y_i` and `z_i` span
`k`-planes. Their row/column union has dimension `k(2m-k)`. Projecting the
remaining radial products into the `(m-k)^2`-dimensional complementary
matrix space gives generic rank `min(r-k,(m-k)^2)`. Subtracting the radial
intersection gives (2). Coordinate product witnesses prove that projected
rank condition; finitely many required nonempty opens intersect. In
particular `dim V_i=L` whenever `H>=L`.

The support cuts keep only integer counts `d_ij`, the number of rows/columns
of label `i` assigned to first-axis coordinate `j`. They require

\[
 \sum_i d_{ij}=H,\quad n_i:=\sum_jd_{ij}\le L,
 \quad\sum_{i\in J}d_{ij}\le\dim\sum_{i\in J}V_i.          \tag{3}
\]

Here the first factors are allowed all `a` coordinates. This note does
**not** claim that the resulting allocation respects an independently
prescribed two-coordinate support pattern or realizes independent actual
subspaces. Those are stronger questions.

## 2. Uniform integer feasibility of every unrestricted subset cut

### Theorem 1

Let `a>=2`, `m>=2`, `0<=r<=m^2`, `H=m^2-r`, and `c=m-1`. Assume

\[
r\ge m,\qquad 2rc\ge aH.                                \tag{4}
\]

There exist nonnegative integers `d_ij` with

\[
 \sum_i d_{ij}=H,\qquad d_{ij}\le c,
 \qquad\sum_jd_{ij}\le2c.                                \tag{5}
\]

Consequently every cut in (3), with its exact generic capacity (2), is
satisfied.

**Proof.** Use the integral flow network consisting of source, `r` label
vertices, `a` coordinate vertices, and sink. Give source-to-label edges
capacity `2c`, every label-to-coordinate edge capacity `c`, and each
coordinate-to-sink edge capacity `H`. The necessary and sufficient demand
inequalities for a set of `t` coordinate vertices are

\[
 tH\le r\min\{tc,2c\},\qquad 1\le t\le a.               \tag{6}
\]

These follow directly from the minimum-cut theorem: for each label one
chooses whether its source edge or its `t` edges into the demand set cross
the cut. At `t=1`, (6) is `H<=rc`, equivalent to `r>=m` since
`m^2-r<=r(m-1)` iff `m^2<=rm`. For `t>=2`, (6) follows from
`tH<=aH<=2rc`. Integral capacities therefore give an integral flow of
value `aH`, proving (5).

If `|J|=k<=m`, its received count is at most `kc`. Since
`c=m-1<=2m-k-1`, this is at most `k(2m-k-1)`; the total received count
is also at most `H`. For `k>=m`, the same total-count bound suffices.
This proves every subset cut, not merely singleton or pair cuts. ∎

### Corollary 2: dimension-count budget

For every `3<=a<=m`, set

\[
 r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

Then Theorem 1 applies. Indeed
`am^2-m(a+2m-2)=(a-2)m(m-1)>0`, so `r>=m`; the ceiling inequality is
exactly `r(2m-2)>=a(m^2-r)`. Thus the entire unrestricted subset-cut
system is integrally feasible for **every** such square format.
Also `H>=L`: set `q=m^2-L`. Since `q>=a`,
`q(a+L)-am^2=L(q-a)>=0`, so the ceiling `r<=q`.
Thus the generic individual long-arm spaces have dimension exactly `L`
throughout this corollary's range.

### Corollary 3: an infinite actual counterfamily to cut sufficiency

Take `a=3`, `m=2p+1`, `p>=1`. Then

\[
 r=3p+1,\quad H=4p^2+p,\quad L=4p,
 \qquad rL-3H=p.
\]

Every subset cut passes by Corollary 2. Nevertheless Friedland's equation
(5.4), citing Strassen, gives generic rank `3p+2`, so no actual tangent
witness at `r=3p+1` exists. Hence integral feasibility of these cuts is not
sufficient even for actual generic Segre tangent quotients.

The family is expressly excluded in Friedland's conjecture; it is used as
a control showing that the proof mechanism needs geometry beyond counts.
It is not a disproof of the conjecture or of sufficiency supplemented by
additional hypotheses that exclude this mechanism.

### Elementary actual control at `(3,3,3)`

Here `r=4`, `H=5`, `L=4`. Independent projective changes in the two long
factors put four generic pairs into the form `(e_i,e_i)`, `i=1,2,3`,
and `(1,1)`, where `1=(1,1,1)`. This uses the fact that four points in
general position form a projective frame in each projective plane;
individual rescalings do not alter `R` or `V_i`. Then

\[
 R=\langle E_{11},E_{22},E_{33},J\rangle,
 \qquad W=\operatorname{Sym}^2(k^3)/R\subset V,
 \quad\dim W=2,
\]

with `J` the all-ones matrix. The symmetric part of each long tangent
has dimension three before quotient and meets `R` in one dimension.
For a coordinate point its two remaining off-diagonal symmetric
classes are independent modulo the sum of all three such classes; for
the all-ones point, a matrix `1 v^T+v 1^T` belongs to `R` exactly when
all entries of `v` are equal. Thus its quotient is all of `W` in each
case: `W subset V_i` for every label.

Any selected subspaces `U_i subset V_i` with total dimension `15` obey

\[
 \sum_{i=1}^4\dim(U_i\cap W)
 \ge\sum_i(\dim U_i+2-4)=7>3\dim W=6.                   \tag{6a}
\]

Restricting (8) below to these intersections proves noninjectivity for
every first-factor tuple. In contrast, Theorem 1 supplies an integral
allocation satisfying every subset cut. This illustrates an actual
subspace missed by all label-count tests; it does not assert that every
higher exceptional format fails by this same explicit subspace.

## 3. Exact selected-square reduction

The matrix (1) has `aH` rows and at most `rL` columns. It is surjective if
and only if there are subspaces `U_i subset V_i` with

\[
 n_i=\dim U_i,\qquad\sum_i n_i=aH,                       \tag{7}
\]

such that its restriction

\[
 C_{x,U}:\bigoplus_i U_i\longrightarrow A\otimes V        \tag{8}
\]

is an isomorphism. The forward implication selects `aH` independent
columns from the union of bases of the `V_i`; the converse is immediate.
In a perfect format with all `dim V_i=L` and `rL=aH`, one must take
`U_i=V_i`.

Nothing in Theorem 1 produces such subspaces with (8) invertible. Its
integers are only potential column counts.

## 4. Star-quiver/perpendicular formulation

Let `Q` have one central vertex `0`, one leaf `i` for each nonzero `U_i`,
and arrows `i -> 0`. Let `M` have central space `V`, leaf spaces `U_i`,
and the actual inclusions as arrows. For nonzero actual first factors
`x_i in A`, let `N_x` have central space `A*`, leaf hyperplanes

\[
 K_i=\{\ell\in A^*: \ell(x_i)=0\},
\]

and their inclusions as arrows.

### Theorem 4

There is a natural isomorphism

\[
 \operatorname{Hom}_Q(M,N_x)\cong\ker(C_{x,U}^*).         \tag{9}
\]

Under (7), `C_{x,U}` is invertible if and only if

\[
 \operatorname{Hom}_Q(M,N_x)=0
 \quad\text{and}\quad
 \operatorname{Ext}^1_Q(M,N_x)=0.                         \tag{10}
\]

**Proof.** A homomorphism consists of a central map `F:V -> A*` and leaf
maps `F_i:U_i -> K_i` satisfying `F|U_i=inclusion o F_i`. The leaf maps
are unique if they exist. Existence is precisely
`F(u)(x_i)=0` for every `u in U_i`, the defining kernel condition for
`C_{x,U}*`. The Euler pairing is

\[
 aH+(a-1)\sum_i n_i-a\sum_i n_i=aH-\sum_i n_i=0.
\]

The standard Hom–Ext exact sequence for an acyclic quiver therefore
gives equal Hom and Ext dimensions. Alternatively, write its differential
explicitly as `(F,(F_i)) -> (F|U_i-inclusion o F_i)`; elimination of the
leaf variables leaves exactly `C_{x,U}*`, and source and target dimensions
are both `a^2H`. This proves (10). ∎

This identifies the determinant with a Schofield perpendicular determinant,
up to an irrelevant nonzero factor from chosen hyperplane bases. It uses
the actual inclusions; no free matrix entries are substituted for them.

## 5. Orbit membership versus semistability

Use the weight `sigma(0)=-a`, `sigma(i)=1` at the nonzero leaves. Then
`sigma dot dim M=0`. In the standard action on polynomial functions,
the coefficient functions of `det C_{x,U}` have this weight: a central
base change contributes inverse determinant to power `a`, and a leaf
base change contributes its determinant.

The quiver semi-invariant spanning theorem, in the explicit block form
of Chindris–Kline, gives

\[
 \exists x:\det C_{x,U}\ne0
 \quad\Longleftrightarrow\quad
 \sigma\in S_Q(M),                                      \tag{11}
\]

where `S_Q(M)` is the orbit semigroup of weights with a semi-invariant
nonzero at this **fixed** representation. Here the quiver datum matrix
has `a` central row blocks and one column block per label, with block
`x_{ij} U_i`; it is literally (8).

King's semistability criterion reduces, for these actual inclusions, to

\[
 \sum_i\dim(U_i\cap W)\le a\dim W
 \qquad\text{for every subspace }W\subset V.              \tag{12}
\]

Indeed a subrepresentation with center `W` has leaf spaces inside
`U_i intersect W`, and choosing those intersections maximizes its weight.
Thus (12) is equivalent to `d sigma in S_Q(M)` for some positive integer
`d`. It is necessary for (8) to be injective also by the elementary
restriction of (8) to `direct_sum(U_i intersect W)`.

For `d sigma`, the same quiver-datum determinant replaces every scalar
coefficient `x_ij` by an independent `d by d` block. Its source is
`direct_sum U_i tensor k^d` and target is `V tensor k^{ad}`. Therefore
semistability certifies a matrix blowup, not necessarily an actual tuple
of scalar first factors. Requiring all blocks to be `x_ij I_d` restores
the original problem and cannot be imposed on a general certificate.

An implication from (12) to (11) requires **saturation at the actual
representation and this weight**. Derksen–Weyman's saturation of the
ambient effective-weight semigroup says a nonzero invariant exists
somewhere in the entire representation space. It does not say that it
is nonzero on the structured locus produced by actual Segre factors.
Chindris proves all orbit semigroups are saturated for all representations
exactly for Dynkin/Euclidean quivers; arbitrary wild quivers admit failures.
This does not assert that a specific actual Segre arrangement fails
saturation. That specific question remains to be proved.

The existing project's cyclic example already demonstrates the scalar
versus blowup gap in this same shared-label block form; it remains the
preferred explicit control and is not duplicated here.

## 6. Why the tame-quotient theorem does not close the odd-axis gap

Chindris–Kline's tame-quotient result assumes that the path algebra modulo
the annihilator of the fixed representation is tame. In the present
star representation this hypothesis has a precise obstruction.

### Proposition 5

Suppose `H>0`, every retained `U_i` is nonzero, the arrows are inclusions,
and (7) holds. If `a>=5`, then the star path algebra modulo `Ann M` is
wild; in fact `Ann M=0` and the star has at least `a` nonzero leaves.

**Proof.** Each `n_i<=H`, so (7) implies at least `a` leaves. A star with
at least five leaves is neither Dynkin nor Euclidean and is wild. Every
vertex idempotent acts nontrivially on its corresponding nonzero summand.
The only other basis elements of its path algebra are the individual
arrows, each acting as a nonzero map from its own leaf summand into the
center. These operators occupy distinct source/target blocks. Therefore
no nonzero linear combination of path-basis operators annihilates `M`.
Its annihilator is zero. ∎

Zero-dimensional selected leaves can simply be deleted; the same lower
bound on the retained leaf count still holds. The proposition does not
rule out other equivalent quivers, special saturation proofs, or an
actual nonzero scalar determinant. It rules out an automatic use of this
particular tame-quotient theorem for the unresolved `a>=5` branch.

## 7. Next exact obligation

For a nonexceptional unresolved format, either construct the actual
scalar nonzero minor directly, or establish for some actual selected
arrangement both (12) and its specific saturation implication

\[
 d\sigma\in S_Q(M)\Longrightarrow\sigma\in S_Q(M).
\]

Checking subset counts, arbitrary ambient genericity, or positive
noncommutative rank alone supplies neither this implication nor the
original tangent witness.

## Primary sources and verification boundary

1. S. Friedland, *On the generic and typical ranks of 3-tensors*,
   arXiv:0805.3777v5, Section 5, equation (5.4) and Conjecture 5.1:
   https://arxiv.org/pdf/0805.3777 .
2. C. Chindris, *Orbit semigroups and the representation type of quivers*,
   arXiv:0708.3413, Theorem 1.1, the Hom–Ext sequence in Section 2,
   Theorems 2.3/2.5, Remark 2.6 and Example 5.1:
   https://arxiv.org/pdf/0708.3413 .
3. C. Chindris and D. Kline, *Edmonds' problem and the membership problem
   for orbit semigroups of quiver representations*, arXiv:2008.13648,
   Section 1.2 block matrices, Theorems 1 and 2:
   https://arxiv.org/pdf/2008.13648 .

The flow and Hom-kernel arguments are given completely above. The
semi-invariant spanning/semistability/saturation facts are explicitly
external dependencies. `verify.py` supplies exact integer flow checks
and modular actual-factor transcription checks; finite controls do not
replace the all-dimensional proofs. No geometric Lean formalization or
official checker acceptance was attempted in this continuation.

Executed controls: 33,226 critical arithmetic formats; 175 complete
integral flow constructions, with every subset capacity in each case
checked by sorted-prefix maxima; 500 odd-exception arithmetic cases;
eight actual-factor Hom-kernel identities over the two primes 1009 and
1013, using identical integer factors across primes. The exceptional
`3x3x3` selected tangent matrix has rank `14/15` and the corresponding
quiver differential rank `44/45`; this numerical observation supplements
the characteristic-zero argument (6a). The three nonexceptional known
control formats have full rank. No new unresolved format is counted.
