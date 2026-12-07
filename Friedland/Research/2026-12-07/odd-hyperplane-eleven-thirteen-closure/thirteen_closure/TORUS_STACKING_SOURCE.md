# Consecutive-minor torus stacking and the actual 9-by-70-by-70 Schur example

2026-12-07. This note proves a general linear-algebra stacking criterion
and checks its hypotheses for one actual three-row Schur family. It
does not extrapolate this finite-format result to arbitrary first
dimension.

## 1. General torus stacking lemma

Let \(R\) be a \(\gamma\)-by-\(Z\) matrix over a characteristic-zero
field, with \(Z=q\gamma\). Let

\[
\lambda_1<\lambda_2<\cdots<\lambda_Z
\]

be distinct integer weights. Suppose every consecutive group of
\(\gamma\) columns has nonzero maximal minor:

\[
\det R_{\,\{(j-1)\gamma+1,\ldots,j\gamma\}}\ne0,
\qquad j=1,\ldots,q.
\]

Then the square stack

\[
\mathcal R(\epsilon)=
\begin{pmatrix}
R\\
R\,\operatorname{diag}(\epsilon^{\lambda_j})\\
R\,\operatorname{diag}(\epsilon^{2\lambda_j})\\
\vdots\\
R\,\operatorname{diag}(\epsilon^{(q-1)\lambda_j})
\end{pmatrix}
\]

has nonzero determinant as a Laurent polynomial in \(\epsilon\).

Proof: expand by the row blocks. A partition of the column set into
sets \(C_b\), each of size \(\gamma\), contributes exponent

\[
E(C)=\sum_{b=0}^{q-1}b\sum_{j\in C_b}\lambda_j
\]

and coefficient, up to a nonzero sign,
\(\prod_b\det R_{C_b}\).
The unique partition minimizing \(E\) assigns the largest \(\gamma\)
weights to \(b=0\), the next largest to \(b=1\), and so on. Indeed,
any smaller weight assigned to a smaller block number than a larger
weight can be swapped to strictly reduce the exponent. At a minimum
no such inversion remains, forcing exactly that partition.
Its coefficient is the product of the assumed consecutive minors and
is nonzero. Permutations inside a row block are already included in
its determinant; they do not produce a new competing group partition.

Thus linear block exponents \(0,1,\ldots,q-1\) suffice. A hierarchy
of successively enormous exponents is unnecessary.

If \(Z\) is not divisible by \(\gamma\), the same argument works with
a final smaller group and an independent selection of that many rows
from its block. The necessary input is full column rank for that
smaller group, in addition to the full-size consecutive minors.

## 2. Application to fixed coordinate marks

For coordinate marks

\[
(x_\ell,y_\ell,z_\ell)=(e_\ell,e_\ell,e_\ell),
\]

the marked core conormal is a coordinate subspace. Diagonal changes
in the three factors preserve every marked projective point and act
on a surviving core coordinate \((i,j,l)\) with character

\[
\lambda_{ijl}=w_i+u_j+v_l.
\]

Apply these diagonal changes to the pure factors of one head block,
leaving its two head coordinates unchanged in each long factor.
The common marked triples change only by nonzero separate scalar
rescalings, which preserve all their tangent and radial row spaces;
they may therefore be restored to their fixed coordinate representatives.
The resulting actual block Schur row space is
\(R\operatorname{diag}(\epsilon^{\lambda_{ijl}})\).

Consequently the stacking lemma concerns actual factor-generated blocks
on the same fixed core. It does not replace them with arbitrary row
spaces. Each block may use a different power of the same diagonal
transformation.

Cross-head commutator conditions need not already hold on this special
torus curve. The nonzero stack minor is a nonzero rational function on
the full irreducible product of the actual block parameter spaces with
the marks fixed. The cross-head determinants are independently nonzero
polynomials on that space. Their opens, the local strip and border
opens, and this stack-minor open therefore intersect. This produces an
actual full configuration after a generic perturbation if necessary.

The argument uses the unrestricted pure first-basis family from the
extended-core border theorem. A restricted family would need the same
stability and nonempty-open hypotheses checked within that family.

## 3. The exact input examined

Source:
odd_cont_20261207/schur_checks/a9_nu1_p1009_coordinate.json.

SHA-256:
c4f435dcc1529fe666cb3af09476036e01bf1c61588cdd75666e273389e6d15c.

The parameters are

\[
a=9,\quad h=4,\quad k=3,\quad \nu=1,\quad
\gamma=3,\quad Z=99,\quad q=33,\quad m=70,
\]

with prime \(1009\). The critical point count is \(r=300\), with zero
slack. The three marks are the first three coordinate diagonal triples.

The allowed coordinate basis of the fixed core is precisely

\[
\mathcal I=\{(i,j,l):
j=l<3\text{ is forbidden},\
i<3\Rightarrow j\ne i,\ l\ne i\}.
\]

There are 99 such triples: 7 in each of the three marked first slices,
and 13 in each of the other six first slices.

The analysis script reconstructed the first two saved blocks directly
from all literal first, second and third tangent arms at their nine
pure points, and the four mixed head arms at each coordinate mark.
No helper from the source generator was imported. Eliminating their
180 border coordinates gave exactly the saved three-row Schur matrices,
including every coefficient.

## 4. Single-column, pair, and triple results

For each of the first two reconstructed blocks:

- every one of its 99 columns is nonzero;
- every one of its 4,851 column pairs is linearly independent;
- every coordinate fiber obtained by fixing any two of \(i,j,l\)
  has the maximal possible rank \(\min(3,\text{fiber size})\).

Among all \(\binom{99}{3}=156,849\) triple minors, the first block has
157 zero residues modulo 1009 and the second has 166.
Their zero sets are disjoint.

This last conclusion is stronger than treating those zeros as
experimental evidence of structure: every single triple minor has
an actual saved nonzero witness. Each witness has nonzero elimination
pivots modulo 1009, so its rational characteristic-zero chart is defined,
and its nonzero modular minor lifts to a nonzero rational minor.
The finitely many nonempty triple-minor opens intersect on this fixed
coordinate-mark parameter space. Therefore a generic one-block matrix
in this particular \(a=9,h=4,k=3\) family has every three columns
independent.

That is a finite-format assertion with complete witnesses. It is not
a proof of the same property for arbitrary \(a,h,k\).

## 5. A particularly simple additive ordering already works

The first saved block alone has all 33 consecutive minors nonzero for

\[
w_i=16i,\qquad u_j=4j,\qquad v_l=l.
\]

The weights are the ordinary flattened tensor-coordinate indices
\(16i+4j+l\), restricted to \(\mathcal I\). All six lexicographic
orders of the three coordinate axes also have zero failing consecutive
triples in this first block.

Applying the stacking lemma with its natural ordering therefore gives
an optimal 33-block construction from one actual three-row family
member and diagonal transformations. A direct finite-field evaluation
at \(\epsilon=11\), using block exponents \(0,\ldots,32\), additionally
has exact stack rank 99. This finite evaluation is consistent with the
nonzero-leading-coefficient proof.

The complete list of 33 natural triple minors, both zero sets, the
coordinate-fiber checks and the direct torus-stack result are in
gamma3_column_results.json. The reproducible script is
analyze_gamma3_columns.py; its concise output is gamma3_column_audit.log.

## 6. What remains for a uniform gamma-three theorem

The combinatorial part is now explicit. For arbitrary parameters it
would be enough to prove that some additive ordering of the fixed core
coordinates has nonzero consecutive three-column minors in the actual
one-block Schur family.

It is unnecessary to prove that the family fills an arbitrary
Grassmannian, or even that all triples are independent. Only the
triples in the selected ordering are needed, and each may initially
use a different actual witness; their finitely many nonzero-minor
opens then coexist.

The present one-format audit found no persistent one-, two-, or
three-column obstruction. It supplies neither an arbitrary-dimensional
minor proof nor an inference from finite tests to the whole odd sector.
