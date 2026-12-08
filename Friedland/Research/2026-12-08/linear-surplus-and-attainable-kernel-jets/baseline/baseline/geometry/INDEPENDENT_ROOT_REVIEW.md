# Independent review of the actual-equation controls and openness transfer

2026-12-08. This review was performed by the full-residual geometry workstream
after writing the detector proofs. It reviews the root workstream's separate
implementation and transfer theorem; it is not an additional finite-sample
argument for their infinite-dimensional hypotheses.

## 1. Reviewed snapshots

| File relative to `next_round/` | SHA256 reviewed |
|---|---|
| `root/verify_full_gamma_literal.py` | `c049de75bbe68cf4cb46099ba028a44b9ace2b66e758a50df6b2e938886b0bcf` |
| `root/FULL_GAMMA_LITERAL_CHECKS.json` | `76549f707cddc0db8fdf8aeb299a21250891e3e47d94cfe5dd277699620bc6cb` |
| `root/OPENNESS_TRANSFER.md` | `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24` |

The immutable literal-equation source against which the implementation was
compared is `EXTENDED_CORE_BORDER_AND_SCHUR.md`, Git blob
`4de8cff192e6416b8e4f0ffe8ad3154809bb13c4`. Its original checking engine is
Git blob `924759da2370f5cb7aa7b0f077fff1b12762ffb9`; the reviewed root script
uses its own elimination rather than importing the predicted detector.

## 2. Original-equation implementation

The script correctly constructs, for each slice and each other pure point,

\[
(t_l-t_i)p_i(Z_l-Z_i)+(t_l^2-t_i^2)q_i(Y_l-Y_i)
+(t_l-t_i)(t_l^2-t_i^2)c_i=-F_i(Y_l-Y_i,Z_l-Z_i).
\]

The sign of the inhomogeneous right side and the ordering of the two strip
blocks agree with the original source. There are \(a-1\) independent radial
rows and \(2s+1=a\) strip/corner columns per slice. Row reduction therefore
leaves exactly one homogeneous variable per slice, as required by \(\nu=1\).
The chosen free variable is not assumed to be the starred p-coordinate;
arbitrary pivot choices are legitimate changes of coordinates in the
one-dimensional homogeneous solution space.

The mixed rows use p-star, t times p-star, q-star, and t squared times q-star.
Both actual core-tail corrections are evaluated independently:

\[
F_i(Y_i,c_*),\qquad F_i(b_*,Z_i).
\]

For the selected B-star controls the latter is nonzero. The implementation
adds it after solving the radial equations; it does not discard it or
replace it with a predicted cancellation. Thus the final rank tests would
detect an incorrect use of the reserved-only residual-column formula for
a star tensor.

The selected forms belong to the actual mixed core conormal: the script
checks \(X\alpha=0\), and none of its cells has both long indices at the
star. These two facts kill every mixed tangent arm, including the full
first arms. The script also verifies that the selected first covectors and
mixed first factors have their claimed ranks.

No root-of-\(Q_a\) response identity, generic-alpha determinant, or predicted
Schur entries are fed to the rank matrices. The actual nodes are the
integers \(1,\ldots,a\), and the original factors produce the equations.
Products occurring in NumPy's int64 arrays remain well below overflow in
the checked dimensions; the three-factor radial RHS uses Python integers
before reduction.

The rational lift explanation is valid. Choose the sampled first covectors
and the free coefficients of the mixed rows as integers. Compute the kernel
basis by the same pivot scheme over \(\mathbb Q\); all pivot denominators
are nonzero modulo the stated prime. The resulting rational actual factors
specialize to the recorded factors, so each witnessed nonzero modular minor
is a nonzero rational minor.

## 3. Assignment corrections and meaningful negative controls

The first reviewed version correctly exposed the failure of an unshifted
full-width projection: its selected \(L=3,b=0\) cell has zero response.
The proved assignment shifts the selected B offsets by one and reverses
the C powers, producing the consecutive product-degree interval and a
positive coefficient at that cell.

A second discrepancy was identified in review for a stripe with an extra
C-column of height two. Its power must be \(4+2=6\); simply assigning
power five gives a repeated response and loses a rank. The current reviewed
script computes the projected column heights and uses their cumulative
sums exactly as in the proof. Its unused slots retain the remaining distinct
inherited powers.

Both failures are retained as negative controls, with the same random
first factors used for the corresponding successful corrected controls:

| Dimension and shape | Legacy residual rank | Proved-assignment residual rank |
|---|---:|---:|
| \(a=49\), full reserved projection | 22 | \(\gamma=23\) |
| \(a=55\), stripe plus a height-two C-column | 28 | \(\gamma=29\) |

The homogeneous ranks remain \(a\) in both negative controls. Hence the
tests distinguish failure of the actual detector from failure of radial or
homogeneous admissibility.

The final reviewed output has 20 positive controls in dimensions
\(49,51,53,55\), all with homogeneous rank \(a\) and augmented rank
\(a+\gamma\), plus these two negative controls. They include the full first
axis, the largest extra-first-index cases, full reserved projections, and
all five possible two-extra-cell star-stripe patterns. These computations
are independent finite checks of the written proofs, not a replacement
for the Borel classification or projective incidence argument.

## 4. Openness transfer and expected core rank

The reviewed transfer theorem is valid. Its fixed ambient incidence is

\[
\{(\mu,V):V\in\operatorname{Gr}(d,E),\ C_\mu V=0\}.
\]

It is closed in a product with a projective Grassmannian, and therefore its
projection is proper even when \(\dim\ker C_\mu\) changes. For each fixed
actual head, both full homogeneous-column rank and augmented rank on V are
open conditions. At a special tuple the universal detector hypothesis gives
a finite subcover of the relevant Grassmannian fiber. The closed complement
has proper closed image, whose complement is the desired neighborhood.

The use of every \(0\le d\le\gamma\) correctly includes admissibility
at \(d=0\) and final small residual kernels. The alternative raw system has
exactly \(a(2h+1)\) homogeneous columns, and the eliminated system has exactly
\(a\nu\) columns. The radial elimination minor depends only on the fixed
pure factors. Thus a hidden increase in homogeneous rank cannot invalidate
the quotient-rank condition after mixed deformation.

The universal premise concerns every plane in the full special conormal.
The Borel theorem provides that premise only after every invariant ideal,
including the star-stripe ideals when needed, has been excluded. The root
note correctly keeps this premise explicit and does not transfer more
detector rows than have been proved.

The expected-core calculation is also correct under
\(k\le a\), \(k-1\le(h-1)^2\). Independent mixed first factors separate
the first slices. An active slice has its own \(2h-1\) matrix tangent plus
\(k-1\) independent projected marked products; an inactive slice has k
independent marked products. Their simultaneous rank conditions are
nonempty opens on one irreducible long-factor parameter space. The sum is
\(k(a+2h-2)\). Intersecting this open with the transferred detector open is
legitimate.

Finally, the algebraic identity
\(q\gamma-Z=r(a+2m-2)-am^2\), with the displayed actual definitions of
\(h,\nu,k,q,r,m\), is correct. The transfer removes the star-core deficit
without increasing the number of residual detector rows. Any claimed
original-parent coverage must still verify the detector range, the width
parity, the critical remainder and the unchanged cross-head reconstruction
hypotheses; the reviewed root note states those limits explicitly.

**Review outcome:** no unresolved defect was found in the three reviewed
snapshots. The two earlier coordinate-assignment errors are repaired in
the pinned script and preserved as expected failing controls.
