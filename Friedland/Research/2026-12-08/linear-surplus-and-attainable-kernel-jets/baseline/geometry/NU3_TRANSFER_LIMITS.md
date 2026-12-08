# What the larger nu1 theorem does and does not transfer to nu3

2026-12-08 JST. This is a limitation analysis of two particular constructions,
not an obstruction to the existence of general nu3 actual-head detectors.
The frozen equations and the frozen old nu3 lift are unchanged.

## 1. The deformation theorem does not change the core width

For a width-two head with core width \(h\), the radial elimination leaves
\(a\nu\) free strip columns, where

\[
\nu=2h-a+2.
\]

At \(a=2s+1\), changing \(h=s\) to \(h=s+1\) changes \(\nu\) from one
to three and the column count from \(a\) to \(3a\). It also introduces
the conormal tensor sectors with one or both long factors in the new
coordinate. The proper-relative-Grassmannian theorem in
`next_round/root/OPENNESS_TRANSFER.md` holds with fixed ambient tensor and
strip spaces. It allows a mixed core kernel to jump within those spaces;
it does not by itself compare these two different width models.

Thus the square-root surplus theorem in
`SQRT_SURPLUS_UNIVERSAL_DETECTORS.md` cannot simply be renamed a nu3 theorem.
An actual homogeneous rank witness and detection of the new conormal
directions are both necessary.

## 2. Exact rank obstruction in the old zero-E-tail lift

Section 5 of the frozen
`next_round/geometry/sources/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`
(original Git blob `52fb2523512efc953fce06af485ef3be0426ccae`) uses

\[
N=a-5,\qquad d=\gamma-1
\]

ordinary slices, a \(d\)-plane \(W\subset\mathbb C^N\) of first
covectors, and \(N/2\) E-only rows \(Y\) annihilating \(W\). Its extra
coordinate has zero pure tails on these ordinary slices. The two E-strip
eliminations require the square matrices

\[
\begin{bmatrix}Y\\YD\end{bmatrix},\qquad
\begin{bmatrix}Y\\YD^2\end{bmatrix}
\tag{1}
\]

to be invertible. Since every row of \(Y\) belongs to the
\((N-d)\)-dimensional space \(W^\perp\),

\[
\operatorname{rank}\begin{bmatrix}Y\\YD^j\end{bmatrix}
\le2(N-d),\qquad j=1,2.
\tag{2}
\]

Put \(\rho=(a-3)/2\). If \(\gamma>\rho\), then \(2d>N\), and each
matrix in (1) has nullity at least

\[
2d-N=2\gamma-a+3=2(\gamma-\rho)>0.
\tag{3}
\]

The ordinary E-strip variables do not enter the ordinary star equations or
the disjoint special five-slice gadget. Consequently their two families
together leave at least \(4(\gamma-\rho)\) homogeneous kernel dimensions.
No choice of the rows \(Y\), including nongeneric ones, can remove them
within that construction.

Equivalently, the transverse conditions \(W\cap D^jW=0\) used by that
lift are impossible when \(2d>N\). This is an exact dimension obstruction,
not merely a failure of its stated incidence estimate. It explains why a
larger ordinary scalar detector alone does not extend that old nu3 lift to
the square-root surplus range.

## 3. Removing the common first reserve does not complete the proof

If new E-only mixed rows are allowed outside \(W^\perp\), the bound (2)
need not apply. This is a legitimate larger actual-factor family. However,
the old fixed-point proof used the common first reserve to force all
invariant bad planes into its coordinate lower ideals. Dropping that
support condition removes the premise of that particular reduction. The
new family needs a fresh universal detector argument; generic homogeneous
rank alone does not establish it.

There is also a direct failure of the simplest padding attempt. Start with
a nu1 head at surplus \(\gamma_1\), embed its old long cores as codimension
one hyperplanes, set all new E tails to zero, and add \((a+1)/2\) actual
mixed points with both long factors equal to E. The new nu3 surplus is

\[
\gamma_3=\gamma_1+2.
\tag{4}
\]

Suppose that the extra equations eliminate all \(2a\) E-strip unknowns.
For a conormal tensor supported entirely in the old long core, every forcing
term in the E-only equations is zero: the radial forcing uses zero E tails,
and both E-only mixed core-tail terms contract an E factor. The old-core
columns therefore have zero components in the two additional residual rows.
Their residual rank is at most \(\gamma_1\), uniformly over this padded
head family.

The old mixed-core conormal embeds in the new one: an old-core tensor
annihilates all added E-only core tangents automatically. It has dimension
greater than \(\gamma_3\) in the ranges under discussion. Every
\(\gamma_3\)-plane lying in that old conormal is therefore missed by the
naive padded family. This remains true even if the extra first rows are
unrestricted. It is an obstruction to this zero-tail padding construction,
not to a construction allowing nonzero new tails or more general new long
mixed factors.

The alternative of adding only \((a-1)/2\) E-only marks changes the surplus
to \(\gamma_1-2\). It provides just \(2a-2\) E-strip equations for
\(2a\) variables. With zero E tails and the same separation, its
homogeneous kernel has dimension at least two, so it does not give an
admissible head either.

## 4. The precise remaining obligation

A useful nu3 extension must make new strip variables interact with enough
actual mixed equations while retaining detection of the old conormal sector
and the new E-arm sectors. Nonzero new tails, more general mixed long
factors, a new local gadget with a larger surplus ratio, or a different
fixed-point classification are possible directions. None is supplied by the
fixed-ambient openness theorem or by the larger nu1 result alone.

Accordingly, the new nu1 theorem improves its own width parity. The already
proved both-parity tail remains a separate frozen result until a valid
opposite-parity extension or another exact transfer is proved.
