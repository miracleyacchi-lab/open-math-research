# Why the smallest four-mark anchor cannot be used

2026-12-08. This is a negative result for one proposed local seed,
not a counterexample to the original conjecture or to the later
`n≥2` anchor construction.

Consider dimensions `(A,B,C)=(3,5,3)`, four full generic marked
tangents, no additional C-only arms, and three A-only arms. The
naive expected conormal is `45−4·9−3·3=0`. Its actual conormal
is nonzero.

The four first vectors and the four third vectors are each projective
frames. After independent changes of basis and rescalings, identify
the two 3-spaces so that both ordered lists are

\[
e_1,e_2,e_3,e_1+e_2+e_3.
\]

The four B factors are independent; take them as the first four
coordinate vectors. An own conormal is then a list of five 3-by-3
matrices `M_i`. At the first four B columns, the full tangent
conditions leave one line of skew-symmetric matrices each: the
skew matrix whose kernel contains the corresponding own vector.
At the fifth B column, the B-arm equations only impose annihilation
of the four diagonal rank-one products. Thus

\[
M_5\in L=\{M:\ M_{11}=M_{22}=M_{33}=0,
\ \sum_{i,j}M_{ij}=0\},\qquad\dim L=5.
\]

This `L` is the direct sum of the three-dimensional skew space and
a two-dimensional symmetric space `S`. Consequently the own conormal
has dimension `4+5=9`, as expected before probes.

Write an A-only probe as `(y^{(e)},z_e)`. Its three equations are

\[
\sum_{i=1}^{5}y_i^{(e)}M_i z_e=0.
\]

Contracting the output with `z_e^T` kills every skew term, so it yields
the scalar functional

\[
y_5^{(e)}z_e^T S z_e
\]

on the two-dimensional symmetric space `S`. For three probes these
three scalar functionals are linearly dependent. This gives a nonzero
linear relation among their nine scalar output rows: if one of the
third vectors is zero the conclusion is immediate; otherwise any
nonzero dependence has a nonzero row coefficient in the corresponding
probe block. Thus the three probes impose at most eight independent
conditions on the nine-dimensional own conormal.

The generic corank is therefore at least one. The retained literal
integer negative control in `anchor4_results/anchor4_n1_h0_mod1009.json`
and its 1013 counterpart gives rank 44, so a nonzero 44-by-44 integer
minor also proves that the generic corank is exactly one. This finite
control is compatible with, and not the source of, the symbolic
non-surjectivity argument.

The later anchor theorem begins at `n=2`, where extra actual C-only
pairs break this obstruction. The failed `n=1,b=5` seed is not used
in any of its growth chains.
