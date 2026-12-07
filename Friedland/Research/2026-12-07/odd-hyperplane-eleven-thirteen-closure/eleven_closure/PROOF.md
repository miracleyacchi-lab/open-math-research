# All square widths for first dimension eleven

2026-12-07 JST. Computer-assisted mathematical proof of the exact original
tangent witness. This does not claim geometric Lean verification, official
acceptance, closure of all odd first dimensions, or literature priority.

## 1. The theorem and its quantifiers

For every integer m>=11, put

\[
 R(m)=\left\lceil\frac{11m^2}{2m+9}\right\rceil.
\]

There are R(m) fixed triples of vectors in C^11,C^m,C^m whose full
three-arm tangent spaces span C^11 tensor C^m tensor C^m. Their
coordinates may be taken in {0,...,22m^2}. In particular, the fixed
factors precede the arbitrary target tensor in the quantifier order of
the original assigned parent. The complex generic rank is exactly R(m).

## 2. Exact finite reduction, valid for all later widths

Division gives

\[
 R(m)=\left\lceil\frac{11m}{2}-\frac{99}{4}
                  +\frac{891}{4(2m+9)}\right\rceil.
\]

At a fixed parity the correction to 11 floor(m/2) is nonincreasing.
The complete set consisting of the initial two widths and all subsequent
strict correction drops is

\[
 A_{11}=\{11,12,15,16,17,20,23,26,31,36,45,60,85,144,441\}.
\]

For even widths the last correction drop is exactly 144, since
891<=3(2m+9) starts there in even parity; the correction then equals -24.
For odd widths the last drop is exactly 441, since 891<=2m+9 starts
there; the correction then equals -19. Every previous interval endpoint
is obtained from the defining integer ceiling inequalities. The general
proof in ../odd_anchor/PROOF.md gives a direct quotient-interval
enumeration, and its independent checker verifies this exact list.
Consequently every nonanchor m>=13 satisfies

\[
 R(m)=R(m-2)+11.
\]

The pinned universal width-two border theorem, original research Git
blob 8a13ad2749218954d25d2368d71983664490c57e, gives actual width-two
growth by eleven points. Its threshold is satisfied at every n>=11:

\[
 \frac{11n^2}{2n+9}-\frac{11(2n-9)}4
 =\frac{891}{4(2n+9)}>0.
\]

The full-span and border minors are nonzero polynomials on the SAME
old-factor space. Their nonempty opens intersect; filling the border
and then correcting the old block proves the gluing implication.
Induction on width, starting at the listed anchors, covers every m>=11.

## 3. Fourteen exact original-factor certificates

All anchors except 441 have new saved actual factors at prime 1009.
For each one split the two long spaces into q two-dimensional head
blocks and a common h-dimensional core. Put eleven pure points in
each head and k=R-11q mixed points in the core.

| m | R | h | q | k | Core rank | Core dimension / stack rank |
|---:|---:|---:|---:|---:|---:|---:|
|11|43|5|3|10|190|85|
|12|48|6|3|15|315|81|
|15|64|5|5|9|171|104|
|16|69|6|5|14|294|102|
|17|74|5|6|8|152|123|
|20|90|6|7|13|273|123|
|23|106|5|9|7|133|142|
|26|122|6|10|12|252|144|
|31|149|5|13|6|114|161|
|36|176|6|15|11|231|165|
|45|225|5|20|5|95|180|
|60|307|6|27|10|210|186|
|85|444|5|40|4|76|199|
|144|768|6|69|9|189|207|

The producer computes the actual full mixed-core tangent matrix C,
then its kernel K. It does not infer dim K from a generic formula or
assume independence of more than eleven marked first vectors. All
heads use this SAME K and the SAME mixed factors.

For each head it constructs the literal three derivative families of
its eleven pure points, and the four head-direction arms of every
mixed point. The local coordinate columns split into border and core.
The border ranks are 264 at h=5 and 308 at h=6. Eliminating the border
leaves actual Schur rows on K. The stacked rows have rank dim K.

The remaining cross-head equations are not discarded. For each head b,
with first basis X_b and slopes t_b,s_b, define

\[
 L_b=X_b\operatorname{diag}(t_b)X_b^{-1},\qquad
 M_b=X_b\operatorname{diag}(s_b)X_b^{-1}.
\]

The exact conormal reconstruction lemma reduces each ordered pair b!=c
to the square coefficient matrix [L_b,M_c]. The producer chooses the
head factors so that all these matrices are invertible at 1009 while
retaining the local and stacked ranks. Thus all sectors of the original
global conormal vanish for the SAME factors at the SAME prime.

The final accepted certificates contain 232 local head blocks and
7,986 ordered cross-head pairs. Every border, common-core stack, and
cross-head matrix passed the independent checker. The generator's
recorded candidate draws are retained, including the rejected head
specializations; rejection of a specialization is not a generic defect.

## 4. Independent acceptance and direct full-matrix controls

generate.py uses the pinned original local-row constructor and its
increasing-column Gauss--Jordan routine. replay_independent.py imports
none of that code. It rebuilds every coefficient from the literal
derivatives, pivots from the last column using forward elimination and
back substitution, and computes a different common core kernel.

For each local block the checker computes the LEFT kernel of the
transposed border matrix. Multiplying it by the restricted core matrix
produces the compatibility rows directly; this differs from the
producer's border elimination. The checker recomputes every stack rank
and every ordered cross-head rank and compares the exact rank traces.
No saved intermediate matrix or claimed generic dimension is trusted.

As an additional check of the local-to-global assembly, the saved
factors at widths 11,12,15 were passed to the independent C++ routine
that constructs the FULL original global three-arm Jacobian. It found
ranks 1331,1584,2475 respectively, equal to the full row counts. Its
source SHA256 is
abe585bdf652381222df8046b5e5750d406b364783186334fbfbb6a442825916.
No dense global Jacobian is claimed for the other eleven seeds.

## 5. The last odd anchor

The pinned uniform odd-grid theorem, original Git blob
903041c9b891409b5763a54354e3908e60b0d61e, supplies

\[
 d=9,\quad g=49,\quad a=d+2=11,\quad
 m=dg=441,\quad r=g^2=2401.
\]

Its point count is perfect:

\[
 11\cdot441^2=2401(2\cdot441+9).
\]

It supplies the remaining actual full-span seed. No auxiliary-arm
lemma or assumption about first-axis splitting is needed in this
eleven-dimensional proof.

## 6. Characteristic zero and exact bounded factors

The finite certificates have integer factors between zero and 1008.
Their nonzero finite-field maximal minors are nonzero integers, so the
same global matrices have full rank over Q and C. These finite factors
already obey the required bound 22m^2.

At an arbitrary propagated width, write N=11m^2. A maximal minor of the
original Jacobian is an integer polynomial of total degree at most 2N.
By the univariate root bound applied successively to its variables, a
nonzero such polynomial cannot vanish on all of {0,...,2N} in every
coordinate. Thus fixed factors in Fin(22m^2+1) exist in the exact
original quantifier order.

The sum of r rank-one tangent spaces has dimension at most
r(11+2m-2). The usual parametrization dimension bound gives generic
rank at least R(m); the full-rank differential gives the reverse bound.

## 7. Reproduction and status

From this directory:

```sh
OPENBLAS_NUM_THREADS=1 python3 generate.py
OPENBLAS_NUM_THREADS=1 python3 replay_independent.py
```

The second command alone accepts the saved compact factor certificates;
it must report 14 seeds,232 blocks,7,986 ordered cross-head pairs.
generation_results.json and independent_results.json contain the exact
counts and SHA256 values. generation.log and add_m36.log record the
two generation stages; independent.log and add_m36.log record their
separate acceptance stages. The three dense original controls are in
literal_small_results.json and literal_small.log.

This is a proof for every width at a=11 by finite exact certificates
and infinite induction. It is not a proof for every odd a, a Lean
kernel result, or an official submission. See the parent bundle's
SOURCE_MANIFEST.json for exact inherited geometric dependencies.
