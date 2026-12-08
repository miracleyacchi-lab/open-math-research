# Which existing theorem applies to the three-dimensional core?

Date: 2026-12-08. Independent source and hypothesis audit.

## 1. The actual interpolation problem

Write \(a=2s\ge6\), \(b=2a-1\), and
\[
A=U_1\oplus\cdots\oplus U_s,\qquad \dim U_i=2,\qquad \dim D=3.
\]
The core in `../../actual-two-block-completion/local-construction/TRIPLE_SUPPORT_ATTEMPT.md`
asks for the span of:

* the full affine Segre tangent spaces at \(a\) points, of which \(s\) have
  their first factor in an assigned \(U_i\), and \(s\) have first factors in
  assigned sums of three of these planes;
* \(a(a-1)=s(b-1)\) subspaces \(x_l\otimes y_l\otimes D\), with exactly
  \(b-1\) first factors in each assigned \(U_i\).

Every displayed subspace uses the factors of its actual label. The
first, second, and third tangent arms of a full point are not independent
samples. The dimension budget is exactly
\[
a(a+b+1)+3a(a-1)=3ab.
\]
Consequently the required conclusion is zero conormal, not an estimate
with positive expected dimension.

## 2. Unrestricted partial tangents have the same counts

With all factors unrestricted, the corresponding Abo--Ottaviani--Peterson
statement is
\[
T(a-1,2a-2,2;\ a;\ 0,0,a(a-1)),
\]
or, after putting \(D\) first,
\[
T(2,a-1,2a-2;\ a;\ a(a-1),0,0).
\]
The \(T\)-notation uses projective dimensions, whereas all dimensions in
Section 1 are vector-space dimensions.

The retained exact triple theorem in
`../../../2026-12-07/exact-triple-tile-rectangular/PROOF.md`
does establish that unrestricted assertion: substitute

\[
(\dim V_1,\dim V_2,\dim V_3)=(3,a,2a-1),\quad
t=a,\quad E=a(a-1)
\]

into its \(3\le t\le\dim V_2\) branch. Its conormal formula gives
\[
\left[3a(2a-1)-a(a+(2a-1)+1)-3a(a-1)\right]_+=0.
\]

This is a useful exact comparison, but it does not prove the required
restricted assertion. That proof constructs auxiliary pairs without
the assigned \(U_i\) restriction. A polynomial minor that is nonzero on
the unrestricted parameter space may vanish identically on a proper
linear subspace. Its nonvanishing on the assigned-support parameter
space therefore needs its own witness or argument.

## 3. What the primary source supplies

Primary source: Hirotachi Abo, Giorgio Ottaviani, Chris Peterson,
*Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3,
2 August 2006, [PDF](https://arxiv.org/pdf/math/0607191v3).

Relevant exact locations are Lemma 2.2, Definition 3.2, and Theorems
3.4--3.5. Lemma 2.2 identifies the affine tangent arms. Definition 3.2
defines \(T\) using generic full points and generic partial-tangent
points. Theorems 3.4--3.5 justify a factor-space split when both induced
problems satisfy the required rank and abundance hypotheses. Their
proof preserves the factors shared by the arms of each label.

Thus AOP provides the correct specialization framework; it does not
remove the assigned-support hypothesis in Section 1. In particular,
equality of the displayed dimension budget by itself verifies neither
child rank nor the original rank.

## 4. The precise bridge needed for a support-preserving construction

Let \(\mathcal P\) be the product of the vector spaces of allowed
factors, with a full point contributing one first factor, one second
factor, and one third factor. A first factor constrained to a sum of
assigned planes contributes that one linear subspace to \(\mathcal P\).
This parameter space is irreducible, and its polynomial coordinate
ring is an integral domain.

Suppose a factor-space specialization separates an old sector and a new
sector, but these sectors use the same first and third factors of some
full points. If a minor \(f\) for the old sector and a minor \(g\) for
the new sector are each nonzero polynomials on this same parameter
space, then \(fg\ne0\). The two ranks can therefore hold simultaneously.
No assertion that the shared factors are independent between sectors
is needed or permitted.

A witness may set some allowed first-factor components to zero. It
still proves a minor nonzero on \(\mathcal P\). Multiplying that minor
by the finitely many coordinates or other nonzero polynomials defining
the desired generic chart shows that its nonvanishing locus also
meets that chart. This includes requiring all three designated plane
components of a mixed point to be nonzero and requiring the own
second-factor vectors to form bases.

For a cluster decomposition, the same argument applies once the
restriction of the original tangent system to each first-factor
cluster is literally identified. Full points in another cluster
contribute first-arm-only conditions. Their second and third factors
are shared global variables; local nonzero minors can still be
multiplied in the global parameter ring. Replacing those factors by
independent copies and omitting this pullback check would not suffice.

These are the checks to be made for the separate growth construction.
They are algebraic nonvanishing arguments, not consequences of the
unrestricted rank formula alone.

## Scope

This note audits a particular restricted auxiliary interpolation
problem and explains the exact relation to a primary specialization
theorem. It does not claim to have checked all publications on tensor
rank, and it does not establish Friedland's conjecture for arbitrary
admissible formats.
