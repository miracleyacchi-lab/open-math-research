# Independent review of attainable kernels and receiver jets

2026-12-08 JST. Reviewer: `/root/linear_surplus_ferrers`.

**Verdict: PASS for the stated transfer criteria and the two actual
shared-factor control families.** No unresolved odd Friedland format is
closed by this note, and no Lean verification is asserted.

## 1. Exact reviewed source and scope

The complete reviewed proof is
`round4/mixed/ATTAINABLE_KERNEL_JETS.md`, SHA-256
`caa816d6da70cde5f3c53a95a742c27020e85c334bf1d5845c1880a4fbb69d5e`.

The literal checker inspected for consistency is
`round4/mixed/verify_attainable_jets.py`, SHA-256
`069b4377c0ce2bfcff171b2f547969c758d03bd6aa18a0b0556efa3cf6f72c13`.
The review also read the saved report, which binds those same proof and
checker hashes, and the relevant frozen pair-normal-form and actual
mixed-map definitions. The controls were not rerun in this review; the
review independently derives the symbolic claims below. No reviewed or
previously finalized source was edited.

The main audit targets were graph closure versus arbitrary special kernel
directions, finite-jet completion, the exact tight-family determinant,
preservation of shared factors, and the distinction between formal arcs
and rational/polynomial arcs.

## 2. Attainability and source saturation

Theorem 1 uses the closure of the graph of the **common actual-family**
kernel tuple, not a product of independently chosen special kernels. The
restriction of the actual mixed contraction to the tautological bundles
is regular. Its full-rank locus is open; a nonempty such open in the graph
closure meets the dense graph. This proves existence at an actual
generic-rank tuple. Keeping the specified mixed first components fixed is
legitimate because the same regular contraction remains defined on the
factor chart.

For a group with generic kernel dimension zero, its Grassmannian is a
point. Its attainable limit is zero even when the full special kernel
jumps. The note consistently retains this distinction. No assertion that
an arbitrary favorable plane in a special kernel is attainable is used.

For an actual formal arc over \(R=\mathbb C[[\tau]]\), the quotient
\(E_R/L\) embeds into the free target of the constraint map, so it is
torsion free. It is finitely generated over a discrete valuation ring,
hence free; the kernel is a direct summand. Reduction therefore preserves
its generic rank and gives the actual Grassmannian limit. This validates
the saturated-kernel construction without replacing it by
\(\ker C(0)\).

The first obstruction follows exactly from

\[
C_0v_0=0,\qquad C_0v_1+C_1v_0=0.
\]

Modulo \(\operatorname{im}C_0\), it gives
\(\pi C_1v_0=0\). Containment of the actual limiting kernel is proved;
equality is asserted only when dimensions agree. The higher-obstruction
discussion also correctly retains compatible lifts, and explicitly avoids
claiming that an arbitrary finite jet extends to a formal solution.
Dividing a row whose entries are all divisible by \(\tau\) preserves
its kernel over \(R\); the stated Schur-complement procedure is thus
consistent with saturation.

## 3. Receiver regularization and the formal-arcs caveat

If \(Q\in\mathrm{GL}(H_{\mathbb C((\tau))})\) makes \(QA\)
regular with full-column-rank reduction, then \(A\) has full column rank
over \(\mathbb C((\tau))\). The note correctly derives a nonzero
maximal minor of the **original** block matrix of local constraints and
the actual common mixed rows. A nonzero formal pullback of that regular
minor means the minor is not identically zero on the actual factor chart;
some complex factor point therefore has the required rank.

This does not require convergence of the formal arc. The final reviewed
Theorem 3 does not substitute a numerical complex value into a general
formal power series. Numerical nonzero parameter specialization is claimed
only when the actual factor arc is polynomial or rational. In that case
the original block matrix has rational entries, so a nonzero original
minor becomes a nonzero polynomial after clearing denominators. This
remains valid even if the chosen saturated kernel basis itself is formal.

The same \(Q\) must act on the single actual receiver, and all source
kernels must come from the same arc. The joint regularized matrix must
have full rank. The note does not infer this from separate injections or
from a dimension count. Its effective coefficient-test application retains
these requirements and the original receiver dimension.

## 4. Finite-jet completion and shared inactive groups

In Lemma 4, let the selected original active minor have leading term
\(c\tau^v\). Substituting
\(x^0(\tau)+\tau^N a\), with \(N>v\), changes every polynomial in
the actual factor coordinates by a multiple of \(\tau^N\). Therefore
the coefficient \(c\tau^v\) survives for **every** tail coefficient
choice. This is preservation of an original active determinant, rather
than a claim that an independently chosen receiver is unchanged.

For each inactive group, a nonempty inverse image of its zero-kernel
open provides at least one maximal minor with nonzero pullback in the
coefficient variables. The product of finitely many such nonzero
polynomials is nonzero on the irreducible affine coefficient space.
Choosing coefficients outside its zero set makes every inactive minor
nonzero at \(\tau=1\), and hence nonzero as a polynomial in \(\tau\).
The inactive kernels therefore vanish over \(\mathbb C(\tau)\).

The weaker nonempty-inverse-image form is the one relevant to the two
families: the first group's own factors and the mixed mark can remain
fixed, so the tail evaluation need not dominate the entire parameter
space. It suffices that the free tails realize arbitrary own points of
the second group. Its explicit zero-conormal witness uses only its own
points, so the remaining fixed first-only conditions cannot obstruct that
witness. The note meets this requirement.

## 5. Independent calculation of the tight family

Write \(t=m-2\), \(h=t/2\), and
\(w_i=(-\lambda_i,1)\), with distinct nonzero \(\lambda_i\).
The own diagonal points kill the marked square. The mixed first-only
equation kills \(F(p,q)\). Using the note's strip and core variables,
the outside equations are precisely

\[
V=0,\quad W+\tau a_1w_1=0,\quad U+\tau b_2w_2=0,
\]

\[
a_{2j-1}w_{2j-1}+\tau a_{2j}w_{2j}=0,\qquad
b_{2j-1}w_{2j-1}+\tau b_{2j}w_{2j}=0\quad(2\le j\le h),
\]

\[
a_2w_2+\tau V+\tau^2b_1w_1=0.
\]

The cross term \(F(1,2)\) is indeed a marked-square zero term.
Independence of the relevant \(w_i\)'s, and absence of torsion over
\(R\), force \(a_2=b_1=0\) and all \(a_i,b_i\) with \(i\ge3\)
to vanish. The saturated kernel is therefore freely generated by

\[
(u_i,v_i)_{i=1}^t,\ a_1,\ b_2,
\quad W=-\tau a_1w_1,\quad U=-\tau b_2w_2.
\]

There are exactly \(2t+2=2m-2\) independent columns, and their reductions
remain independent. At mixed first component \((1,0)\), the receiver
has diagonal entries \(-\lambda_i\) twice, together with
\(\tau\lambda_1\) and \(\tau\lambda_2\). Its determinant is
exactly, up to ordering sign,

\[
\tau^2\lambda_1\lambda_2\prod_{i=1}^t\lambda_i^2.
\]

This verifies the claimed actual shared-family receiver determinant and
the exact source/receiver dimension equality. Dividing only the two
core-star receiver rows by \(\tau\) gives a nonzero constant limit.

At \(\tau=0\), the special active kernel has dimension
\(3t+1=3m-5\): the visible \(2t\) directions coexist with \(t+1=m-1\)
off-star directions. The first source obstruction kills the even strip
directions with indices at least four, but leaves \(b_1\), whose first
appearance is at order \(\tau^2\). Thus its dimension is
\(2t+3=d_1+1\). The second obstruction kills \(b_1\), leaving the
correct saturated limiting \(d_1\)-plane. Its \(a_1,b_2\) directions
are still invisible to the ordinary special receiver. Source saturation
and receiver jets therefore solve different, explicitly exhibited
problems; the negative control is valid.

## 6. The original augmented minor has order m

Impose the own A1 tangents and the full mixed A1 tangent first. After
relabeling its marked column, these are \(m-1\) diagonal pair tangents
with distinct slopes \(\lambda_1,\ldots,\lambda_t,0\). Their conormal
dimension is \(2m\). The remaining coordinates are the off-star strip
coefficients, two scalar core-star coordinates on the mixed annihilator
line \(w_0=(0,1)\), and the two components of \(V\).

The outside core point kills \(V\) with constant determinant. The first
row and column probes have determinants proportional to
\(\tau\lambda_1\) and \(\tau\lambda_2\). Each remaining row or
column probe has determinant
\(\tau\det(w_{2j-1},w_{2j})\). There are \(2h\) such row/column
probes altogether. The final cross has determinant
\(\tau^2\det(w_2,w_1)\) on the two remaining coordinates.
All the displayed constants are nonzero. The residual determinant thus
has exact order

\[
2h+2=m.
\]

This does give an original active augmented minor: select a constant
independent pivot set from the own and mixed tangent rows, then append
the original \(2m\) outside first-arm rows. Constant elimination and a
constant change to the displayed quotient basis multiply its determinant
only by nonzero constants. No formal receiver row division is used in
this original-minor assertion.

Free tails of order \(\tau^{m+1}\) in the second group's own factor
records therefore preserve this leading coefficient exactly. At
\(\tau=1\) those tails can realize \(m\) diagonal own pair points
with distinct slopes. Such points have zero conormal: diagonal cells are
killed by first arms, and every off-diagonal cell lies in two independent
annihilator lines. The second group's generic kernel is consequently
zero on the completed common arc.

The global count is

\[
r=(m-2)+m+1=2m-1
 =\left\lceil\frac{4m^2}{2m+2}\right\rceil\quad(m\ge4).
\]

When the second group's local kernel vanishes, the common mixed map
reduces to the verified active map. All first-only evaluations and own
long arms use the same perturbed long-factor records. This supplies the
claimed actual A=4 tight-count control family.

## 7. First family, controls, and remaining scope

The first family has \(t\) own first-group marks, \(m+1\) own second-
group marks, and one mixed mark, for \(r=2m\). Its saturated active
kernel consists of the \(2t\) visible strip directions; the first
source obstruction already removes the other \(t\) special directions.
The receiver minor is \(\pm\prod_i\lambda_i^2\). Its completion uses
the same valid inactive-group argument. For \(m\ge6\), two different
even indices exhibit an unsampled special inactive cell, so an inactive
kernel jump is explicitly present. This agrees with the stated purpose
of that family, one point above the A=4 critical count.

The saved finite report contains 16 configurations at primes 101 and
1009, for \(m=4,6,8,10\) in both families, 48 nonzero-arc samples, and
16 actual common-factor tail completions. The checker uses literal pair
constraints and a constant quotient basis for the original-minor test.
Its interpolation degree bounds account for the quadratic cross record;
the number of distinct tested parameters exceeds those bounds. These
controls support transcription and implementation, while the symbolic
arguments establish the infinite even-m families.

The final note correctly leaves simultaneous receiver separation for
several active groups at arbitrary odd critical budgets unresolved. The
two families have one active pair group, and A=4 coverage was already
known in the project. The criteria do not permit independently chosen
effective receivers, arbitrary unattainable special planes, or charging
a merely special inactive kernel to the generic receiver budget. No
further mathematical correction is requested at the reviewed hash.
