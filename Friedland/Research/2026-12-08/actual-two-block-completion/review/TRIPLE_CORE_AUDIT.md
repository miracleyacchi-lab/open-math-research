# Independent audit of the three-support core reduction

2026-12-08 JST. Reviewed the complete mathematical body of
[TRIPLE_SUPPORT_ATTEMPT.md](../local-construction/TRIPLE_SUPPORT_ATTEMPT.md)
at final SHA256 `1cc36af60c5f5a1a2c11cc575f540eaa3dc98526c82dc7df6a685af89f91d4a4`.
The reduction and its stated parameter sharing are valid. The remaining
square determinant is not proved nonzero by this argument.

## 1. Label counts and exact cell separation

For \(a=2s\ge6\), \(b=2a-1\), \(c=3a\), \(r=a^2\), the first
axis has \(s\) planes. Every ordinary three-dimensional C-cell receives
two pure labels per plane, hence \(a\) labels. The last cell receives
\(s\) pure and \(s\) mixed labels, again \(a\). Every plane therefore
has \(2(a-1)+1=b\) pure labels. The total is precisely \(a^2\).

The cyclic support \(\{\alpha,\alpha+1,\alpha+2\}\) contains three
distinct groups for every \(s\ge3\), and every group has degree three.

The tangent decomposition by C-cell is exact. A first arm or B-arm is
confined to the cell containing that label's \(z\). A C-arm
\(x\otimes y\otimes C\) has independent directions in each cell.
Thus the tangent span is a direct sum of its cell spans; the common
factor values are shared parameters, but no omitted linear equation
couples the cell outputs.

## 2. The ordinary-cell proof preserves the actual factors

For one group, its \(b\) pure \(y\)'s form a basis of \(B\), and
its pure first directions are distinct. At an own \(z_i\), the own
B-arm makes the conormal column \(\eta_i\otimes u\), with
\(\eta_i(x_i)=0\). The other own C-arms kill \(u\) on the other
\(b-1\) pure \(y\)'s, while the first arm kills it on \(y_i\).
Therefore the entire group column is zero. Two independent own
\(z\)'s in an ordinary cell consequently leave exactly the form
\(F_g\otimes\ell_g\) asserted in the source.

The required C-factor open is nonempty. For example, the covectors
\(\ell_g\) can be chosen on a Vandermonde curve so that every three
are independent. In each plane \(\ker\ell_g\), choose its two own
\(z\)'s independently and outside the finitely many intersections
with the other planes. This gives all the nonzero cross evaluations
used in the reduction simultaneously.

For fixed \(g\), the \(a-2\) other labels in that cell are disjoint
from its own pure list and from the mixed labels. Their \(y\)'s
define \(Y_g\) of dimension \(a-2\), so \(B/Y_g\) has dimension
\(a+1\). The \(b\) own actual rank-one pairs and the three incident
mixed pairs have total count

\[
b+3=2a+2=\dim\bigl(U_g\otimes(B/Y_g)\bigr).
\]

Their factors are independently variable for this individual test:
the three mixed components in \(U_g\) are free, and all three mixed
\(y\)'s are outside the lists defining \(Y_g\) and the own pairs.
Coordinate rank-one vectors witness a nonzero spanning minor.
The fact that these same mixed \(y\)'s occur in other groups does
not invalidate the test. Each local minor is a nonzero polynomial
on the common irreducible factor space; a finite product makes all
tests hold at the same factors.

For a mixed label its three scalar C-arm evaluations multiply three
independent \(\ell_g\)'s. They therefore separate into exactly the
three scalar conditions used above. This completes all ordinary cells
without introducing independently prescribed quotient maps.

## 3. The source projection onto the core is surjective

The core data consist of its \(a\) full labels and the actual
\(x,y\) pairs from all \(a(a-1)\) ordinary labels. The latter give
\(b-1\) C-only pairs in each first-plane group. All these factors
are original variables, and the forgotten variables are just the
ordinary labels' C factors in their assigned cells. Thus every actual
core datum has a global preimage.

A nonzero core maximal minor would pull back to a nonzero polynomial.
Its nonvanishing and the ordinary-cell spanning opens can coexist by
their product. Conversely, the core remains a direct summand of the
restricted global tangent system. Hence on the common generic open,
the remaining global corank is precisely the core corank.

The exact budget is

\[
a(a+b+1)+3a(a-1)=3ab.
\]

This is a dimension budget, not an independence proof for the core.

## 4. The pencil chart is attained by actual pure pairs

With \(T_g y_i=\lambda_i y_i\), the annihilator of the pure pair
span is correctly written

\[
Q_g=(-H_gT_g,H_g),\qquad H_g:B\longrightarrow D^*.
\]

The composition order is essential and is correct: evaluation at
\((1,\lambda_i)\otimes y_i\) gives
\(-H_gT_gy_i+\lambda_iH_gy_i=0\).

The proposed basis chart is nonempty in the actual source space.
Fix independent core vectors \(y_1,\ldots,y_a\) and a complementary
\((a-1)\)-space in \(B\). For each \(g\), make \(y_g\) an eigenvector
and pair each other \(y_l\) with a complementary basis vector in an
invertible two-dimensional block. Choose these blocks with simple,
mutually disjoint spectra, also distinct from the eigenvalue at
\(y_g\). Then

\[
\{y_l:1\le l\le a\}\ \cup\ \{T_gy_l:l\ne g\}
\]

is a basis of \(B\). The other \(b-1\) eigenvectors of \(T_g\)
are precisely valid choices for the actual ordinary pure \(y\)'s
in this group, with their eigenvalues as first-factor slopes. Thus
the chart does not assume operators unavailable from the original
rank-one pairs. Different groups' ordinary pair variables are disjoint.

## 5. Exact equations and the square determinant

At the group's pure core point, its B-arm gives
\(z_g^TH_g(\lambda_g I-T_g)=0\). Simplicity of the eigenvalue
means this row is a multiple of the left eigenvector at \(\lambda_g\).
Its own first arm evaluates that multiple at \(y_g\) and forces
it to zero. Hence \(z_g^TH_g=0\), as stated.

The first arms of every full core point act in every first-plane
group, even for mixed labels not incident to that group. The source
retains all these equations in (10). On the displayed B-basis, and
for pairwise nonproportional core \(z\)'s, they leave:

- two parameters in \(H_gy_g\in\operatorname{ann}(z_g)\);
- one parameter in each \(H_gy_l\) and \(H_gT_gy_l\), for \(l\ne g\),
  lying in \(\operatorname{ann}(z_g,z_l)\).

This gives exactly \(2+2(a-1)=2a\) parameters per group, hence
\(s(2a)=a^2\) in total.

For a mixed component \((p_{g\alpha},q_{g\alpha})\), contraction
of the pencil gives \(H_g(q_{g\alpha}I-p_{g\alpha}T_g)\).
Both equations (11), including their summation over the actual
three-group support and their use of the same \(y_\alpha,z_\alpha\),
are therefore the literal remaining C- and B-arm equations.

By the already imposed first arms, their outputs lie in
\(\operatorname{ann}(z_\alpha)\) and
\(\operatorname{ann}(y_\alpha)\), respectively. The target dimension
per mixed label is consequently

\[
(3-1)+(b-1)=2a.
\]

Thus the remaining map is genuinely square of size \(a^2\). Choosing
bases in these kernels and the preceding domain gives rational
coefficients on the stated chart; clearing nonzero pivot denominators
preserves the determinant nonvanishing problem. This determinant is
equivalent to the actual core being full on that chart. Its universal
nonvanishing has not been established.

Original full-C tests and tests of this specialized C-dimension-three
core are distinct. Neither a previous unrestricted-C control nor a
finite collection of core controls proves the all-\(s\) determinant
statement. The final source and its `CORE_CHECK.json` now distinguish
them explicitly, recording actual core partial/final ranks \(162/198\)
for \(a=6\) and \(296/360\) for \(a=8\), at both stated primes. These
match the dimensions \(3ab-a^2\) and \(3ab\); they are finite core
certificates. The mathematical reduction reviewed here makes no
all-dimensional inference from them.
