# Independent audit of the all-own-direction closure

2026-12-09 JST. Reviewed Sections 3--4, Theorems 3--4, of
[gradient/PROOF.md](../gradient/PROOF.md), SHA-256
75dbf8385ce47753fec375d877abb840635608ff63fc722ef9f69e19f4180854.
The carrier-spanning Theorem 2 is an input to this audit; its chain
construction is not independently reproved here. Subject to that
proved input, no gap was found in the new closure argument.
No additional numerical tests were run.

## 1. The fixed scalar space and all-own kernel span

For distinct own first directions, every off-diagonal cell in the
marked t-by-t square is annihilated by two different directions,
and each diagonal cell is killed by its radial arm. Thus every
actual conormal is in P* tensor V, where V is exactly the scalar
space in (10), independent of all the own first directions.

Scalar evaluation on the square-zero bilinear forms is faithful:
a nonzero bilinear form is not the zero polynomial on A times B.
Successive point evaluations therefore have the maximum generic
rank. The displayed count is correct:

\[
2\dim V=2ab-2t^2-2E=t(a+b-2t)+1=ts+1.
\]

The own long-arm map B has ts target coordinates and, by the
retained exact pair theorem, a one-dimensional kernel on the
same generic factor open. Hence B is onto. Its preimages V_j of
the individual coordinate summands have dimension s+1. Every
vector in H=P* tensor V is the sum of lifts from those summands,
up to a vector of ker B already in every V_j. This proves
\(\sum_jV_j=H\).

Theorem 2 supplies kernel-line spanning of each V_j while only
the j-th own direction varies. Its finitely many permuted rank
opens can be intersected with the scalar evaluation and B-rank
opens. Their sum therefore proves the all-own-direction span,
without assuming arbitrary generic subspaces.

The common long factors may be fixed first: a nonzero polynomial
minor in the long and own factors has a nonzero coefficient when
expanded in the own factors. Excluding the zero locus of that
coefficient gives a nonempty open of the long-factor space whose
fibers have the required nonempty own-factor opens. The assertion
is not made for every exceptional fixed tuple of long factors.

## 2. The scalar gradient formula

After normalizing the t own pairs and the distinguished external
pair, the marked square and the distinguished row/column meet
only outside that square. The two relevant scalar dimensions
before the other E-1 external evaluations are

\[
ab-t^2-1,\qquad (a-1)(b-1)-t^2.
\]

The latter is nonnegative because t<a<=b. Maximal generic scalar
evaluation on both spaces leaves N and [N-L]+ dimensions.
Their difference is min(N,L), proving (14).

Contraction by a freely chosen first component sends P* tensor V
onto V. Linearity thus identifies the span of actual mixed
evaluations with G_0(V). The same argument applies simultaneously
to finitely many distinguished labels by intersecting minor opens.

## 3. Arithmetic in the arbitrary-k even-axis statement

The residual-one identity with r=pt+k is

\[
2ab=t(L+2p)+2k+1,\qquad \sigma=kL-p.
\]

It forces t and s to be odd. Since a-t and b-t are positive,
s>=3. If s=3, their ordered values are 1,2 and substitution gives

\[
p=5/2+(3-2k)/(2t)<3
\]

for k>=1,t>=5. This contradicts c=2p>=b=t+2>=7.
Therefore s>=5, and

\[
N-L=((t-2)s-4t+5)/2\ge(t-5)/2\ge0.
\]

Every mixed receiver is consequently the full scalar gradient
image. The budget \(\sigma\ge0\) supplies kL>=p.

## 4. Independent choices really coexist in the global actual tuple

For each plane block, its own first directions affect only its
own conormal. Other blocks see those labels through radial arms,
which do not depend on these first directions. All blocks retain
the same long pairs.

The projection from the supported global actual-factor space
onto any prescribed local tuple is surjective: all long pairs
are free and that block's own first factors are free. Thus the
local nonzero-minor conditions coexist on one common long tuple.
This step establishes local generic statements, not by itself
global image independence.

The latter comes from the attainable-span argument. For one
block and fixed own factors, changing one mixed component and
subtracting two attainable vectors isolates that receiver.
Taking spans over the own choices and using Theorem 3 gives

\[
T_i=\bigoplus_jG_j(V^{(i)})=\bigoplus_jW_j.
\]

The final notation V^(i) is correctly defined as that block's
scalar space, distinct from the carrier V_j earlier in the proof.

There are p kernel lines and dim W=kL>=p. Choose p independent
vectors in the common span W, one for each block. Each is a
finite linear combination of actual attainable columns from
that block. A nonzero p-by-p minor expands multilinearly, so
at least one term chooses one actual column per block and is
nonzero. The own factors of distinct blocks and the mixed
components in those blocks are independent parameters, hence
these selected choices coexist.

For each mixed label, its separately selected block components
combine into its single full first factor. Intersecting the
resulting minor open with the nonzero-factor opens preserves
nonemptiness. There is no need to choose different first
components for different vectors in one conormal: each conormal
is one-dimensional here. This is precisely why the argument
does not automatically extend to higher residual dimensions.

## 5. Conclusion and scope

The new assembly establishes actual mixed-map injectivity for
the stated even-axis, residual-one, t>=5 branch for any positive
k. The generic-rank equality follows from the literal tangent
criterion and the usual dimension lower bound.

The proof does not cover t=3, higher-dimensional pair residuals,
or an odd-axis triple block. It therefore does not complete the
full Friedland conjecture. The fixed finite controls are not
used as an inference to unbounded dimensions; the symbolic
spanning and multilinear-selection argument supplies that step.
