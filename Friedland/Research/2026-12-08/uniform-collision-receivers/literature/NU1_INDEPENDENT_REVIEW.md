# Independent mathematical review of the full nu1 five-sevenths cap

2026-12-08 JST. Result: **PASS as a paper proof**, with the scope below.
This review is independent of the author's arithmetic and matrix scripts.
It does not assert that the tensor geometry has been formalized in Lean.

## Reviewed snapshot

| File in `../nu1/` | SHA-256 |
|---|---|
| `NU1_CHAIN_RECEIVERS.md` | `a107b205970576bbebb8309a014f7ed5bf624da479d43db1be763aac023088b7` |
| `FULL_NU1_FIVE_SEVENTHS_CAP.md` | `478d85bc5c96ec289a903b361ae0abae92daad1103430ffe76cb033daff396de` |

The accepted statement is the full actual width-two detector for odd
`a >= 97`, positive `gamma = 4k-a`, and `7gamma <= 5a`. The head may depend
on the target plane; no single head is asserted to detect every plane.
The old full theorem supplies `5gamma <= 3a`; the new constructions
supply the remaining range. The fixed mixed star tuple and the open
unrestricted transfer retain their distinct quantifiers.

## 1. Literal model and rank strata

I checked the equations against the frozen
`linear-surplus-and-attainable-kernel-jets/ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`
and its `sources/SQRT_SURPLUS_UNIVERSAL_DETECTORS.md`, Sections 4--6.
The homogeneous matrix is `[XD^3;XD^4;X;XD^2]`. For the star source, the
fourth component cancels with the actual mixed correction, leaving the
column `(0,0,-XD^2 alpha0,0)`. With `p=D^3v` and
`q=v+P-lambda D^2 alpha0`, the exact fourth column is
`D^2 q + D^4 alpha0 lambda`, and
`P=q-D^(-3)p+lambda D^2 alpha0`. Thus the reconstruction used in the
dimension counts is valid for the actual source, including its special
coefficient.

For rank one, using the actual vector `p` gives
`(D-dI)p in U`. Off the spectrum the projective fiber has dimension
`ell-1`; at a spectral value the kernel adds at most one dimension.
The additional `pi(p)=0` locus is contained in `P(pi(DU))`.
Therefore the line-family dimension is at most `ell`. The analogous
corrected second pair has bound `ell+1`, including its coefficient-zero
locus. For a fixed line, the two output coefficients determine each
actual pair injectively by the transversality assumptions. Distinguishing
an active first pair from a vanishing first pair gives the stated
projective bound `ell+3`; it does not overcount an unrelated quotient lift.

For rank two, the saturated normal-rank-one relation spaces are exactly
the entire first or entire second pair. The displayed cubic determinant
proves this classification directly. In these two cases the actual
relations eliminate the corresponding pair, and the source dimension
gives projective dimension at most `gamma-1`. For normal rank two, a
nonzero determinant has degree at most three. A zero matrix at a node
uses at least two orders of that determinant; hence the *sum* of the
nodewise rank deficiencies is at most three, including exceptional
strata. Counting `2ell` right-side parameters, four relation-space
parameters, at most three node freedoms and one special coefficient,
then reconstructing `P`, gives affine `2ell+8` and projective `2ell+7`.
No additional independent source variables may be added after this
reconstruction.

The rank-three polynomial has distinct powers `0,2,3,4`, so a nonzero
relation never gives the zero polynomial. Its node-zero count and the
projectivization give `gamma+ell+6`. Rank zero is empty. I recomputed all
four margins in equation (17); they are positive from
`a-gamma >= 2a/7` and `a >= 97`. Every fixed rank-r candidate imposes
exactly `kr` independent conditions on the ordered rows of X in
`U-perp`. This proves the incidence claim with every rank stratum included.

## 2. Actual response injection and all fixed planes

The large-projection construction uses the prior response map, not
ordinary polynomial multiplication. Its coordinate-deletion hypothesis
is `gamma <= c_rho`; the new lower bound
`c_rho-gamma >= (rho-44)/14 > 0` is valid for `rho >= 47`.
The disjoint-node construction and the independent monomial witnesses
for transversality give two nonempty opens on the same first-covector
parameter space. Their intersection is legitimate even though the chosen
long bases are fixed first. The bounds for the star stripe keep all tail
powers within the inherited lists, preserve the exceptional overflow
constant, and retain the coefficient-gap support argument. None uses the
obsolete restriction `delta >= gamma`.

The core sector table follows from the full tangent-space identity (24).
The solvable group preserves the flag starting with W. An outside-W cell
at a second long coordinate costs at least `2(delta+1)` cells; a second
long-star direction costs at least `2rho+1`. An outside-W first stripe
and a long-star stripe cost at least `delta+rho+1`. The strict bounds in
Section 8 exclude all these combinations. Thus the two listed types are
exhaustive, including the full W column forced by an outside first cell.

For invariance, the head parameter space is the full family of admissible
actual heads with common mixed long lines, containing the displayed
monomial witnesses and their coordinate transports. It is not restricted
to the particular numerical nodes or monomial lists. Changing the basis
of M preserves the actual mixed tangent span by (24); hence it preserves
this family. The closed bad locus and the inherited Borel argument apply
to this family. The subsequent unrestricted deformation uses the pinned
proper relative-Grassmannian theorem, including possible kernel jumps.

## 3. Local blocks, global allocation and outside first stripes

I recomputed the chain recurrences and the two kernel vectors. The row
ratios of `[v,D^3w]` are strictly increasing, so every two-row minor is
nonzero. The matrix `XD^(-n)[v,D^3w]` has the two distinct geometric bases
`1/2` and `16` after a common scaling, with nonzero column factors for
every integer `n >= 4`. This gives the claimed monomial injection.
The full-rank identity for `[X;XD^(n-n0)]` proves distinct seven-slice
hyperplanes and quotient-surjectivity without a finite-exponent argument.

All support vectors in Sections 4--5 belong to W. Their support
complements contain independent rows of the two-column homogeneous image.
The generalized Vandermonde argument is therefore applied on an
injectively mapped coordinate subspace. For repeated groups plus
singletons, each condition `R not contained in H_n` is independently
nonempty, and the irreducible parameter-space intersection preserves
column independence. All seven partitions of five are covered, with
exactly the stated all-equal-exponent obstruction.

The block counts in (16) agree simultaneously for slices, marks, residual
dimensions and reserve dimensions. The previously audited ordered-prefix
allocation theorem applies with deficit capacity five and ordinary
capacity three: its proof requires precisely the common least label,
distinct labels within each row and `ell <= gamma-d`, all present here.
Independent row/block scalar variables and actual block-node scaling
give a unique leading coefficient; a feasible allocation alone would
not suffice.

For an outside-W first stripe, the entire W base column is injected first.
Its quotient consists of one line for each seven-block. Each other
monomial is onto each such line from that block's reserve. Distinct
weights `Mi+n` give the claimed nonzero joint minor for all extra cells
using shared first covectors. Its nonempty open intersects the open of
full W bases. The onto map at the base exponent then chooses the outside
prefix to fill the remaining quotient, and its classes are independent
modulo W. The actual row-span invariance justifies transporting this
adapted basis back to the prescribed fixed plane.

## Scope

No mathematical gap was found in this snapshot. The result enlarges a
universal-detector cap and can be supplied to the existing exact stacking
interface. It does not itself establish a new width threshold without
the separate ceiling/parity computation, and it does not prove the
remaining small-width Friedland cases. The source manifest and execution
logs should be kept with the final integration; they are provenance and
transcription checks, distinct from this paper review.
