# Independent audit: Borel six-plane reduction and both uniform Schur gadgets

2026-12-07 JST. Final mathematical review and exact rational reconstruction. Both required fixed gadgets and all six detector families passed. I found no gap in the Borel reduction, the symbolic scalar transfer, the restricted-mark genericity argument, the optimal stacking conclusion, or the exact parity gates reviewed here. This is a paper/computer-assisted result, not a Lean kernel proof or official submission.

## 1. Exact scope and inputs

The reviewed argument proves optimal three-row stacking in the two arbitrary-dimensional regimes

\[
\begin{array}{c|c|c|c|c}
&a&h&k&Z\\\hline
\nu=1&4u+1&2u&u+1&16u^3-4u^2-7u+1\\
\nu=3&4u+3&2u+2&3u+3&16u^3+20u^2+u-3
\end{array}
\qquad(u\ge3).
\]

For fixed common mixed points, each actual head block leaves three Schur rows on the exact fixed core K of dimension Z. The result is generic stack rank min(3q,Z), with the original cross-head equations reconstructed. It is stronger than linear span of the union of row families.

Inputs reviewed:

- `../literature/BOREL_SIX_PLANE_REDUCTION.md`.
- `../root/UNIFORM_INTERPOLATION_IDENTITY.md`.
- Literal nodes and factors in `../geometry/nu1_uniform_gadget.json` and `nu3_uniform_gadget.json`.
- The inherited exact extended-core radial, mixed-head, and cross-head equations.
- The exact width-one gates in `OPTIMAL_STACK_PARITY_GATES.md`.

The independent verifier is `reconstruct_uniform_gadgets.py`. It does not import the producer or use its saved H, Q, L, B, family matrices, coefficient tables, or cutoffs as acceptance data.

## 2. The Borel argument passes independent review

Fix codimension-three support spaces A0,B0,C0 containing all mixed factors. Their annihilators have independent ordered bases alpha_1..alpha_3, beta_1..beta_3, chi_1..chi_3. All tensors in the unused 3-by-3-by-3 product lie in K.

For each admissible actual block, the rank-at-most-two condition on a three-plane S in K is closed in Gr(3,K), either by the tautological bundle determinant or by the raw augmented-rank condition. Intersecting these closed sets over all admissible blocks gives a closed projective universally bad locus. No compactness of the pure-factor open is needed.

The pointwise stabilizers of A0,B0,C0, enlarged by triangular actions on their three-dimensional complements, form a connected solvable algebraic group. They fix every mixed factor, preserve K, and preserve the actual pure-block family. The group also preserves the intrinsic full-rank admissibility condition. Using the full intrinsic open, rather than one fixed pivot chart, correctly avoids a chart-invariance error.

If the bad locus were nonempty, the Borel fixed-point theorem would supply an invariant three-plane S. Suppose some F in S has F(x,-,-) nonzero for x in A0. For every lambda in Ann(A0), the shear g(v)=v+lambda(v)x lies in the group and gives

\[
(g^*-I)F=\lambda\otimes F(x,-,-).
\]

These span three independent vectors of S, all annihilating A0. The original F does not annihilate A0, giving a fourth independent vector and a contradiction. Hence S annihilates A0. Repeating in the other factors proves S is contained in the unused 3-by-3-by-3 product. This argument does not require the marks to span A0.

The product diagonal torus has distinct coordinate weights there, so S is coordinate-spanned. Triangular invariance makes its three coordinate indices a lower order ideal. The only ideals of size three are AA, BB, CC, AB, AC, BC. Thus six actual full-rank detectors exclude every possible fixed point and force the bad locus to be empty.

The invocation of the standard Borel fixed-point theorem has the stated hypotheses: a connected solvable linear algebraic group acting regularly on a nonempty complete variety over C. The supplied primary reference is Milne, Algebraic Groups (2022 corrected edition), Chapter 17, Corollary 17.3. The geometric deduction here is not an imported secant-nondefectivity theorem.

For any residual subspace of dimension at least three, an arbitrary three-plane inside it can consequently be detected with rank three by some block. For dimensions two and one, extend to a three-plane: a universal lower rank on the smaller subspace would imply universal rank at most two on the extension. Thus every step removes min(3,dim residual) dimensions. Independent block parameters then produce a nonzero stack minor of rank min(3q,Z).

## 3. Dimension-preserving restricted marks

The generic core dimension must be retained within the codimension-three support restriction. First factors can be independent because k<=a-3. For each mark, the product-support quotient by its tangent has dimension (h-4)^2. Independence of the other k-1 product images therefore requires k-1<=(h-4)^2.

In the nu=1 regime this is

\[
u\le(2u-4)^2,
\]

valid at u=3 (3<=4) and thereafter. In the nu=3 regime it is

\[
3u+2\le(2u-2)^2,
\]

whose difference is 4u^2-11u+2, positive at u=3 and increasing thereafter. Distinct product-basis images witness each individual nonzero minor, and all finitely many label conditions intersect on the same irreducible restricted mark space.

Consequently the marked product span meets every ordinary matrix tangent only in its radial line, and independent first factors make the mixed core long-arm contributions direct. The exact dimension is the stated Z. A detector on a lower-rank marked family without this dimension check would not justify the conclusion.

The fixed gadgets and their padding put every actual mark in those same support spaces. The homogeneous and six augmented detector minors are nonzero polynomial conditions there. They coexist with the exact-core-dimension open. This gives a single fixed common marked tuple satisfying all six tests, rather than choosing different marks for successive final blocks.

## 4. Independent symbolic scalar check

The monomial tails and actual radial equations yield the functional ell with

\[
\ell(1)=1,\quad\ell(X)=-t,\quad
\ell(X^d)=0\ (2\le d\le s),
\]

and alternating values above degree s. For p=s+j and the needed small long exponent l, the convolution coefficients at degree s+r are

\[
c_{s+r}=\min(l,j+l-1-r),
\quad 1\le r\le j+l-2.
\]

The constant and linear coefficients contribute 1-2=-1. Thus the scalar coefficient is

\[
-1+\sum_{r=1}^{j+l-2}(-1)^{r-1}\min(l,j+l-1-r).
\]

This equals 1,1,1,2,1 for (j,l)=(1,4),(2,4),(3,4),(1,6),(1,5), respectively. The formula is independent of s once s>=6; the maximum degree is s+5<=2s-1. All selected reserved coordinates exist.

Accordingly the actual Schur detector columns are alpha, t*alpha, t^2*alpha, with the factor two on the chi_1 offset. The six families reconstructed independently were

- AA: (alpha_0,alpha_1,alpha_2).
- BB: (alpha_0,t alpha_0,t^2 alpha_0).
- CC: (alpha_0,2t^2 alpha_0,t alpha_0).
- AB: (alpha_0,alpha_1,t alpha_0).
- AC: (alpha_0,alpha_1,2t^2 alpha_0).
- BC: (alpha_0,t alpha_0,2t^2 alpha_0).

This retains the chi ordering (powers 4,6,5). All six are checked explicitly, rather than counting only four producer families as six independent computations.

## 5. Independent literal-factor reconstruction

For each input, I rebuilt the actual rational homogeneous matrix from X, the head nodes, and (for nu=3) the literal Y/Z star/E coordinates. Its rows use t^-3 and t^-1 in the starred q terms. Multiplying the v_i column by t_i^3 gives the integer matrix with exponents 3,4,0,2 used by the producer; this is an explicit invertible column scaling and leaves the left kernel unchanged. The inhomogeneous matrix is not column-scaled.

I computed a new left-kernel basis with a custom exact Fraction Gaussian elimination scanning pivot columns right to left and choosing the largest available pivot. This differs from the producer's Sympy nullspace routine. I then rebuilt the inhomogeneous matrix E and B=L E. The checks include X^T A=0, rank A=3, rank X=k, full homogeneous column rank, L H=0 for both the rational and scaled matrices, and an explicit nonzero full-column minor.

| Regime | Actual reduced H | Homogeneous rank | Independent integer full-column minor |
|---|---|---:|---|
| nu=1, a0=13,k0=4 | 16 by 13 | 13 | -241351974792947201310720 |
| nu=3, a0=15,k0=12 | 48 by 45 | 45 | Nonzero exact integer stored in the reconstruction JSON |

Input SHA256 values at the verified snapshots are

- nu=1: `af564f518b831ed3e9d82fa102a2aa853ecb69f9ca653bd9a4c392e82b8db0bd`.
- nu=3: `a7c21ceafae6d6af65bb44c4076a678a927a4f98b129990fc3fa558b8152338c`.

No cached H/L/B or producer-generated exponential coefficients enter these acceptance checks.

## 6. Independent Cauchy–Binet certificates for every exponent

For each actual detector matrix D, the verifier independently expands

\[
\det(B\,\operatorname{diag}(t_i^s)D)
=\sum_{|I|=3}\det B_I\det D_I\left(\prod_{i\in I}t_i\right)^s.
\]

It computes the 3-by-3 minors via the permutation definition of determinant and aggregates equal positive exponential bases before testing nonvanishing. It independently chooses a permanent dominance cutoff: the absolute leading term must exceed the sum of the absolute values of all smaller-base terms. Once true, the inequality remains true for every larger exponent. Every exponent before that cutoff is checked exactly. Direct 3-by-3 determinant evaluations also agree with the independently expanded polynomial at all tested prefix exponents and at the cutoff.

The exact results are:

| Regime | Families | Largest base | First exponent | Dominance cutoff |
|---|---|---:|---:|---:|
| nu=1 | All six | 1716=11*12*13 | 6 | 6 |
| nu=3 | AA | 2730=13*14*15 | 7 | 7 |
| nu=3 | BB,CC,BC | 2730 | 7 | 14 |
| nu=3 | AB,AC | 2730 | 7 | 15 |

All finite prefix values are nonzero. Thus the nu=1 detectors are nonzero for every integer s>=6, and the nu=3 detectors for every integer s>=7, including all required even/odd padding exponents.

The nu=3 proof must retain its finite-prefix clauses: BB does not satisfy the stronger sufficient dominance inequality already at the smallest exponent. The final certificate correctly uses nonzero exact prefix evaluations followed by permanent dominance. This is not an extrapolation from checking a bounded set of s.

The saved independent coefficient tables, kernel-derived minors, exact prefix values, margins, and logs are `nu1_independent_*` and `nu3_independent_*`. The root's separate 48 literal radial-plus-head augmented rank controls are additional finite checks; they were not rerun or counted as my checks here.

## 7. Padding and actual global reconstruction

The nu=1 base gadget at a0=13 pads by a four-slice/one-star-point homogeneous block whenever s increases by two. The nu=3 base at a0=15 pads by a four-slice/three-point block. The padded homogeneous matrices are square and invertible on the new free variables, while the three alpha covectors vanish on all new slices. Thus the three surplus rows and all six detector values are exactly those of the base gadget.

The uniform scalar identity is valid in the entire larger radial interpolation system. Adding nodes does not change its value because the involved polynomials remain within the degree bound. This is the necessary check that turns the fixed gadgets into arbitrary-dimensional actual certificates.

After the Borel argument chooses an optimal stack, all cross-head commutator conditions are nonempty polynomial opens on the same product of actual pure-block parameters. They depend on the unrestricted first bases and heads and preserve the common mixed factors. Their intersection with the stack and strip minors is nonempty. Therefore the conclusion concerns the full original literal tangent equations.

## 8. Exact resulting rank and parity gates

The optimal gamma=3 construction gives full span for q>=ceil(Z/3). Its slack is 3q-Z, which is nonnegative and below the denominator, so its count r=aq+k is exactly the expected ceiling.

The independently derived width-one budget and strict ceiling gates in `OPTIMAL_STACK_PARITY_GATES.md` then cover the intervening odd widths. The old odd-grid tail, or the corresponding gamma=1 actual family theorem, begins at precisely the next width when the width-one count becomes one too large. No boundary width is missing.

Consequently both parities are proved for every odd a>=13 and every

\[
\boxed{m\ge2\left\lceil
\frac{a(a-2)^2-3(a-2)}{12}\right\rceil.}
\]

This matches the first stable even expected-rank plateau. The original bounded integer witnesses follow from the original polynomial Jacobian maximal minor and the finite product-grid lemma. The theorem is uniform in the unbounded first dimension; its proof does not impose a numerical cutoff on a.

The remaining assigned problem is the unbounded pre-tail region a<=m<M_e(a), after accounting for previously completed small axes and other proved subregions. This review does not claim those remaining critical seeds, arbitrary rectangles, the full Friedland conjecture, or Lean verification are finished.
