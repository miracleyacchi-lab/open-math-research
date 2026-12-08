# Independent review of the jet and multigraded composition criterion

2026-12-08 JST. Reviewer: `/root/linear_surplus_ferrers`.

**Verdict: PASS for the exact coefficient criterion on the specified
effective limiting family and its stated sufficient return to the actual
family.** This does not supply a missing joint determinant for arbitrary
odd Friedland formats or a Lean verification.

## 1. Reviewed proof and narrow source comparison

Reviewed file: `round4/root/JET_MULTIGRADED_COMPOSITION.md`.

Reviewed SHA-256:
`5e41e03de79f024b6607d5c80f8d5615ab1d8d8f2f7260be3a5156c267b1f932`.

The audit read only the two relevant concurrent comparison sources:

| Source | Exact Git blob | SHA-256 |
|---|---|---|
| `MULTIGRADED_MIXED_DETECTOR.md` | `f50cd17382a204b1aab50804b64ed766a1884501` | `0972d0c3c89faeb0ba9aa6270ace29c09dd3fab969ba4d15e906dc6a74ae890d` |
| `MULTIGRADED_STRICTNESS.md` | `c02afa0f872ffc020708da4fc8926eaa55f15114` | `b1d3cd1d41e0ec9b3e7fd6339f7a1558c882b286db1923218d2c1b35adaba478` |

The local source/receiver-jet input remains the separately reviewed
`ATTAINABLE_KERNEL_JETS.md`, SHA-256
`caa816d6da70cde5f3c53a95a742c27020e85c334bf1d5845c1880a4fbb69d5e`.
The comparison does not rely on unrelated concurrent computations or
promote arithmetic-only Lean checks to a geometric theorem.

## 2. What the strictness example does and does not contradict

In the concurrent example, each source is \(\mathbb C^2\) but each
quota is one. For any fixed nonzero line generators \(v_1,v_2\), choose
\(x_1\notin\mathbb Cv_2\), and choose any \(x_2\ne0\). A covector
which vanishes on \(v_2\) and does not vanish on \(x_1\) proves that
\(x_1\otimes v_1\) and \(v_2\otimes x_2\) are independent.
Thus every fixed pair of source lines can be detected.

Nevertheless
\((v_1(x),v_2(x))=(x_2,-x_1)\) is a nonzero relation of the allowed
multidegrees. Its coefficient spans are both two-dimensional, so it does
not satisfy the quota-one restriction. This confirms the comparison:
unrestricted coefficient injectivity can be stronger than universal
quota detection when the special sources are larger than their quotas.
The example is abstract, not a claimed obstruction in an unresolved
critical tensor format.

After source saturation in the composition theorem, the source of group
\(g\) is exactly \(\mathbb C^{d_g}\). Every coefficient span inside
that source automatically has dimension at most \(d_g\). The obstacle
exhibited by the counterexample is therefore absent. This does not
assert that the resulting coefficient matrix is automatically injective.

## 3. Independent verification of the bounded cofactor argument

Let \(A(x)=[A_g(x_g)]_g\) have \(d=\sum_gd_g\) columns. All
coefficients lie in the polynomial ring of the independent parameter
blocks \(X_g\). If one tuple gives full column rank, one full minor is
a nonzero polynomial; the matrix is injective over the rational function
field. Every polynomial relation is therefore zero, including every
relation in the domain of \(\mathcal T_D\).

Conversely, if no tuple gives full rank, all full minors vanish identically
over \(\mathbb C\), and the rational-function rank is some \(r<d\).
For \(r>0\), select \(r\) independent columns, \(r\) rows with a
nonzero determinant, and one additional column. The signed cofactors of
this \(r\)-by-\((r+1)\) matrix give a nonzero polynomial column
relation on the selected rows. It is also a relation on every row:
the selected \(r\) rows restrict injectively to the \(r\)-dimensional
column span, so a vector in that span which is zero on those rows is
zero everywhere. Equivalently, every additional \((r+1)\)-minor
vanishes over the rational function field, and hence polynomially.

Let \(a_g\) count the selected columns belonging to group \(g\).
There are only \(d_g\) columns in that group, so \(a_g\le d_g\).
The cofactor for a selected column in group \(g\) has multidegree
\(a-1_g\), because every remaining determinant column is homogeneous
linear in its own group variables. Zero cofactors cause no problem.

The common degree padding \(D-a\) has no negative components. Since
every parameter block has dimension at least one, a nonzero monomial of
that multidegree exists. Multiplying all cofactors by this monomial
produces a nonzero relation with component degrees \(D-1_g\), exactly
in the domain of \(\mathcal T_D\). Nonzero multiplication cannot
annihilate the relation in the polynomial ring. For \(r=0\), one
identically zero column gives the same argument starting from the
constant relation. These facts prove both implications without an
unproved degree bound or a genericity assumption on individual matrix
entries.

The criterion is consequently necessary and sufficient for the chosen
effective family, including all group counts and parameter dimensions
in the stated hypotheses.

## 4. Actual parameter dependencies and receiver regularization

The bases \(B_g(\tau)\) are genuine saturated-kernel bases over
\(\mathbb C[[\tau]]\), independent of the mixed-first variables.
The local constraints defining their kernels do not contain those
mixed-first components. All bases and actual long factors still belong
to the same common arc.

One common Laurent matrix \(Q(\tau)\), independent of every \(x_g\),
regularizes every coefficient map. Therefore reduction at \(\tau=0\)
preserves homogeneous linear dependence on each permitted \(x_g\).
The multigraded calculation would not automatically apply to a rational
normalization depending on the mixed-first variables; the note explicitly
excludes that case. Multiple marks can be concatenated without breaking
these dependencies, since different groups' first components vary
independently in the original direct sum.

A genuine change of saturated R-basis has the form
\(B'_g=B_gP_g(\tau)\), with
\(P_g\in\mathrm{GL}_{d_g}(\mathbb C[[\tau]])\). Its effective map is
\(A'_g=A_gP_g(0)\), so its injectivity and the coefficient criterion
are unchanged. The construction-dependent limitations come from the arc
and receiver regularization, not from such an invertible source-basis
change.

## 5. Return to the full original system and grid

Once \(\mathcal T_D\) is injective, its equivalent effective full-rank
tuple gives a regularized receiver matrix of full rank at zero. The
weighted receiver theorem therefore makes the actual mixed map injective
on the original active saturated kernels over
\(\mathbb C((\tau))\). The active augmented matrix has a nonzero
original minor.

The final return to the **full** original system has an additional
condition: every inactive kernel must vanish on the chosen generic arc,
or an actual higher-tail completion preserving the active minor must
have been carried out under the cited lemma's hypotheses. Generic
vanishing somewhere on the whole parameter space alone does not imply
vanishing on a particular arc. The reviewed note states this qualification
in both the setup and the return argument.

Under that condition, the full original constraint matrix has a nonzero
minor. For a general formal arc, this gives existence of a complex point
by nonvanishing of the corresponding original regular function. Numerical
evaluation of a nonconvergent formal arc is not asserted. Polynomial or
rational arcs also admit actual nonzero parameter values away from poles
and minor zeros.

If the equations are the complete original conormal system at the stated
critical count, the corresponding tangent map is surjective. The grid
bound correctly comes from one nonzero **original tangent minor**, whose
degree in each factor coordinate is at most \(2am^2\). The potentially
much larger coefficient determinant is not used to obtain that degree
bound or to alter the original factor-before-target quantifier order.

Failure of the coefficient criterion means only that this selected
effective limiting family lacks an injective tuple. It does not prove
failure of the original tensor family, where another arc, another receiver
regularization, or higher nonzero observations may work.

## 6. Dimension formula and limits of the result

For \(N=\dim P_D\), the standard monomial count gives

\[
N=\prod_g\binom{d_g+l_g-1}{l_g-1},\qquad
\frac{\dim P_{D-1_g}}{\dim P_D}
=\frac{d_g}{d_g+l_g-1}.
\]

Thus the two matrix dimensions are exactly

\[
N\sum_g\frac{d_g^2}{d_g+l_g-1},\qquad hN.
\]

Since \(l_g\ge1\), each summand is at most \(d_g\). The original
receiver budget \(h\ge\sum_gd_g\) therefore implies that the
coefficient matrix has enough rows. This is a dimension check only.
It neither constructs a common regularization nor proves the resulting
coefficient determinant nonzero. The note retains both obligations.

No extra finite testing was needed for this review: the bounded cofactor
relation, monomial dimension count, and actual-family return are symbolic
arguments. The result is a useful exact finite linear target after a
justified source and receiver reduction; it is not additional closed
Friedland coverage on its own.
