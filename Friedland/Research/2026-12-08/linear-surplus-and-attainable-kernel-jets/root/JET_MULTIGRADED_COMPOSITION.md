# Exact multigraded criterion after actual source saturation and receiver jets

2026-12-08 JST. This addendum incorporates a concurrent research-ledger
entry discovered during the final save. It is a proved composition
criterion, not a general actual nonvanishing construction or new range
of Friedland formats. No new Lean verification is claimed.

## 1. Comparison with the concurrent result

The concurrent `multigraded-mixed-detector` note proves an exact universal
criterion for quotas d_g inside possibly larger special kernels W_g.
Its multigraded polynomial-kernel condition includes a restriction that
the coefficient span in each W_g have dimension at most d_g. Omitting
that restriction gives a sufficient linear test, which can be strictly
stronger. The saved `MULTIGRADED_STRICTNESS.md` gives an explicit example:
two groups, d_1=d_2=1, W_1=W_2=C^2, and

\[
M_1(x_1)v_1=x_1\otimes v_1,\qquad
M_2(x_2)v_2=v_2\otimes x_2.
\]

Every prescribed pair of source lines is detectable, but
\((v_1,v_2)=(x_2,-x_1)\) is a nonzero polynomial relation. Its two
coefficient spans have dimension two, exceeding the quotas. This does
not contradict the exact rank-constrained criterion.

Our saturated-kernel construction naturally supplies sources of exactly
their generic dimensions. On those sources the coefficient-span
restriction is automatic. This gives the following exact linear test
for the chosen effective limiting map.

## 2. Actual setup and parameter independence

Let the actual common-factor arc be \(\mu(\tau)\), with saturated
active kernels \(\mathcal L_g\) of rank \(d_g\ge1\) over
\(R=\mathbb C[[\tau]]\). Fix an R-basis matrix \(B_g(\tau)\) for
each kernel. Inactive generic-zero groups have no source in this active
test. Generic vanishing on the entire parameter space does not imply
vanishing on a particular arc; the return to the full system below
requires vanishing along the chosen or completed arc.

Let \(X_g\) be the permitted mixed-first-parameter space of dimension
\(l_g\ge1\). These parameter spaces vary independently; all long
factors and all other actual factors still come from the same arc.
The actual map \(M_g(\tau,x_g)\) is homogeneous linear in \(x_g\).
For several mixed marks, their first components and receiver spaces
are concatenated in the original way.

Assume ONE Laurent matrix \(Q(\tau)\), invertible over
\(K=\mathbb C((\tau))\), has been chosen on the common receiver H.
It is independent of every \(x_g\). Assume it regularizes each
coefficient of every map
\(Q(\tau)M_g(\tau,x_g)B_g(\tau)\). Define

\[
A_g(x_g)=
\left.Q(\tau)M_g(\tau,x_g)B_g(\tau)\right|_{\tau=0}:
\mathbb C^{d_g}\longrightarrow H. \tag{1}
\]

These are linear families with linked actual coefficients. Parameter
independence of Q is needed for the stated multidegrees; a normalization
depending rationally on x_g is not covered by this formulation. Likewise
the B_g must come from the same arc and be independent of the mixed-first
parameters. In the actual conormal setup, those parameters do not enter
the first-only constraints or the own pure-arm constraints defining C_g.

## 3. Exact coefficient criterion at the effective limit

Let \(P_e\) be the multihomogeneous polynomials on \(\prod_gX_g\)
of multidegree \(e\). Put \(D=(d_g)_g\), and let \(1_g\) denote
the g-th unit vector. Form the finite linear map

\[
\mathcal T_D:
\bigoplus_g\left(\mathbb C^{d_g}\otimes P_{D-1_g}\right)
\longrightarrow H\otimes P_D,
\qquad (v_g)\longmapsto\sum_g A_g(x_g)v_g(x). \tag{2}
\]

**Theorem.** The following statements are equivalent:

1. Some tuple \((x_g)_g\) makes the entire effective map
   \(\bigoplus_g\mathbb C^{d_g}\to H\) injective.
2. \(\mathcal T_D\) is injective.

**Proof.** If statement 1 holds, a full column minor of the combined
matrix A(x) is a nonzero polynomial. Hence A is injective over the
rational function field in all x variables. Every polynomial relation,
in particular one in the domain of (2), is zero. Thus statement 2 holds.

Conversely suppose statement 1 fails. Over the rational function field,
let r be the rank of A, strictly less than its number of columns. Choose
r independent columns and r rows with a nonzero r-square determinant,
and one additional column. Signed cofactors on these r+1 columns give
a nonzero polynomial relation. It is a relation on all rows, because
the rank is r over that field. For r=0, any one zero column gives the
constant relation directly.

Let a_g be the number of selected columns from group g. There are only
d_g columns in that group, so a_g<=d_g. The cofactor belonging to a
selected column from g has multidegree a-1_g: each matrix column is
linear in exactly its own group variables. Multiply every cofactor by
the same nonzero monomial of multidegree D-a. Such a monomial exists
because all degree coordinates are nonnegative and each l_g>=1. The
result is a nonzero relation in the domain of (2). This contradicts
statement 2. QED.

The exact source dimension is essential. If a source had dimension
n_g>d_g, the cofactor selection could have a_g>d_g and the needed
degree padding would fail. Equivalently, coefficient spans could exceed
the quotas, exactly as in the concurrent strictness example.

## 4. Return to actual shared factors and the original grid

If (2) is injective, choose the tuple in statement 1. The matrix
\([Q(\tau)M_g(\tau,x_g)B_g(\tau)]_g\) is then regular and has full
column rank at zero. The weighted receiver theorem in
`../mixed/ATTAINABLE_KERNEL_JETS.md` proves injectivity on the original
saturated kernels over K. Actual inactive completion may be performed
using that note's higher-tail lemma when its hypotheses are satisfied.

The active augmented matrix therefore has a nonzero full minor along
the actual arc. To conclude this for the FULL original block matrix,
assume that every inactive kernel already vanishes over K, or carry out
an actual higher-tail completion satisfying the cited lemma and
preserving the active minor. Under that additional condition, all local
constraints and mixed arms together have a nonzero full minor. For a general
formal arc this shows that the corresponding original regular minor is
not identically zero on the actual parameter space, so an actual complex
factor point exists. For a polynomial or rational arc, some nonzero
complex parameter value also works after excluding poles and minor zeros.

If these are the complete original conormal equations at the prescribed
critical point count, the tangent map is surjective. One nonzero original
tangent minor of degree at most 2am^2 gives the assigned fixed coordinate
grid by interpolation, just as before. No degree claim is made about the
larger coefficient determinant (2); it is only a certificate that some
original minor is nonzero.

The equivalence in Section 3 concerns the selected effective limiting
family (1). It is **not** an equivalence with existence of any original
Friedland witness: a poor choice of arc or receiver
regularization may give a bad effective limit even when another
construction would work. A change of genuine saturated R-bases is
invertible at zero and does not change injectivity of the effective map.

## 5. Dimension check and the remaining constructive task

Put

\[
N=\prod_g\binom{d_g+l_g-1}{l_g-1},\qquad h=\dim H.
\]

Then

\[
\dim\operatorname{dom}\mathcal T_D
=N\sum_g\frac{d_g^2}{d_g+l_g-1},
\qquad
\dim\operatorname{codom}\mathcal T_D=hN. \tag{3}
\]

Because l_g>=1, each fraction in (3) is at most d_g. Thus the original
receiver budget h>=sum_g d_g already implies the coefficient matrix has
enough rows. The extra-special-kernel budget in the concurrent note no
longer creates a separate dimension obstruction after source saturation.
This is a size check, not a proof that the coefficient matrix is full rank.

For an unresolved odd format one still has to construct the actual common
arc and a common Q which regularizes every active coefficient map, and
prove that (2) is injective. Its size can grow quickly with the group
count. The theorem provides an exact finite linear target at the effective
limit; it does not supply the missing actual joint determinant on its own.

## Provenance

The concurrent entry was read at research main
`78ea7ae01dfc4690a393895c56b19356291109b0`, ledger
`626b4107bcb8001b056ca8002a43c5549c2df6f9`. The entire preceding ledger
was preserved as an exact prefix. Exact retained comparison sources:

- `../concurrent/sources/MULTIGRADED_MIXED_DETECTOR.md`, Git blob
  `f50cd17382a204b1aab50804b64ed766a1884501`.
- `../concurrent/sources/MULTIGRADED_STRICTNESS.md`, Git blob
  `c02afa0f872ffc020708da4fc8926eaa55f15114`.

The mathematical cofactor argument is written in full above. The source
and receiver-jet hypotheses are the separately reviewed current note
`ATTAINABLE_KERNEL_JETS.md`, SHA-256
`caa816d6da70cde5f3c53a95a742c27020e85c334bf1d5845c1880a4fbb69d5e`.
The concurrent note's arithmetic-only Lean status is not promoted to a
geometric Lean verification here.
