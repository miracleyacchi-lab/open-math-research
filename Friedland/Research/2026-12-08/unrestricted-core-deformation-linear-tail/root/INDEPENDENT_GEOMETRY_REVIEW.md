# Root independent review of the new full-surplus geometry

2026-12-08 JST. This is a mathematical review of the actual written proofs,
not an external peer-review or proof-assistant certification.

## Exact reviewed texts

| File | SHA256 |
|---|---|
| `geometry/FULL_GAMMA_STAR_CORE.md` | `aaeea0cad1c4871ec6e02a237e071fd2f7d9b9036affba6f099c6036a4ede286` |
| `geometry/HIGHER_OVERFLOW_FORMULA.md` | `9998dc413006487d662975a2415601de8f89fab796890e90b27b28eacb03c5c6` |
| `geometry/ONE_OVERFLOW_AND_LOWER_SURPLUSES.md` | `89bcac76494fa6e19fc1d32a93c6c58ca35eee5f7447ea9a4ac000bba03b4ce6` |

The root read all three files and checked their equations against the pinned
literal radial, mixed-tail, and old ordinary-detector sources. The main
full-surplus theorem was also independently reviewed by the mixed-map agent.

## 1. High-degree calculation

The actual functional is defined by reduction modulo the other-node
interpolation polynomial, not by formal high moments. At the sparse nodes
`Q_a(T)=T^a+T-1`, its recurrence `m_(a+n)=m_n-m_(n+1)` is valid because
all evaluation nodes are roots of Q. For product degree `N=a+r`, the
decreasing convolution coefficients are `r+2,r+1,r,...`. The formal tail
sum is `(-1)^(s-1) ceil((r+2)/2) T^N`; the actual tail sum is
`(1-1_(s even)(r+2))T^N`. Their difference gives precisely the positive
high-degree coefficient `floor(s/2)-floor(b/2)`. The nonzero constant in
the degree a-1 response is retained even when its leading coefficient
vanishes.

For the B-star tensor, the literal fourth-row core-tail correction is
nonzero. It cancels its radial contribution and yields the separate
column `(0,0,-XD^(L-2)alpha,0)`. Treating this tensor as a reserved-reserved
tensor would be incorrect. Both corrections are included in the independent
literal controls below.

## 2. The whole invariant-plane problem

The first-factor shear argument uses `a-k>=gamma`, hence a hypothetical
non-annihilating tensor would produce `a-k+1>gamma` independent tensors.
This confines the fixed plane to the annihilator of the actual mixed span.
It does not incorrectly confine the long factors to a gamma-dimensional
reserve. Long stars are instead retained in the chains. A star cell forces
a full stripe of s cells; two stars or a star with a second first/C index
would exceed gamma. The remaining possibilities are exactly the reserved
ideals and a single stripe with at most two ordinary cells.

For an overflowing reserved projection, the reversed Ferrers assignment has
initial degree `A=a-w`, or `A=s+3` in the shifted full-width case. Thus
its degree interval always contains a-1. The support-gap calculation really
applies in every new case. All assigned Y/Z powers are in the inherited
lists; the full-width shift avoids the zero coefficient at `(b,L)=(0,3)`.
The stripe's additional C-column powers must increase by the cumulative
column heights, not merely by the column index.

## 3. Simultaneous columns and incidence

Lagrange interpolation at Q's roots gives consecutive Vandermonde equations
for the zero coefficient gap. A nonzero response vector consequently has
node support at least `a-n`. Since `a-n>gamma-n`, deletion of the rows
used by the extra first-index levels preserves every relevant projection
rank. Disjoint row sets and their indicator covectors provide a nonzero
polynomial witness for simultaneous response independence. The separate
transversality opens for the covector span intersect it by irreducibility.
No incompatible fixed monomial requirements are imposed on those covectors.

The ordinary projective incidence bounds are `a+gamma-1`,
`gamma+ell+6`, and `2ell+3` at ranks 4, 2/3, and 1. Rank zero is excluded
by `U intersect DU=U intersect D^2U=0`. For the stripe the ordinary response
space loses one dimension and the star coefficient adds one; the bound at
ranks 2/3 is unchanged. Rank one is bounded by `2ell+4`, and rank zero by
the direct sum `U + D^2U + <D^4 1>`. With `s=4u+j`, u>=6, the inequalities
`2k-gamma=2u+1>=13` and `k>=18` are strict enough in every case.

Full augmented rank forces X to have k independent rows. This permits
simultaneous transport of the ordered mixed first factors and the selected
annihilator covectors to one fixed tuple. The Borel argument therefore
tests every plane in the full core conormal at that tuple. The root's
separate relative-Grassmannian proof transfers precisely this property to
unrestricted mixed tuples; it does not assert that one head detects all
planes.

The one-overflow proposition has the correct stricter estimate
`2k-gamma=2u+3>7` for u>=3, and fills the only intermediate residue not
covered by the old ordinary theorem. Its small exact bases are not needed
for the main a>=49 corollary, but are recorded with rational-lift data.

## 4. Independent literal controls and useful failures

`verify_full_gamma_literal.py` constructs all radial rows from the original
factor differences. It includes the literal nonzero mixed core-tail terms
and solves only the actual radial systems. It never receives the proposed
reduced residual matrix. At integer nodes, 20 systems at a=49,51,53,55
have homogeneous rank a and augmented rank a+gamma. They include a pure
first-axis plane, maximal extra first-index levels, full-width projections,
and every stripe-extra pattern used at gamma=s+2.

Two initial assignment errors were detected and are retained as intentional
negative controls. The unshifted Y offset with C power3 at a=49 loses one
residual dimension. Assigning C power5 instead of the cumulative-height
power6 for the a=55 two-cell stripe column also loses one. The proved
assignments restore the full rank with the same seeds and without retries.
The final checks assert both positive ranks and both negative rank losses.

These are modular nonzero-minor controls whose pivot denominators are units
at the displayed prime, hence give rational characteristic-zero witnesses.
They do not replace the all-dimensional argument in Sections 1--3.

## Outcome

No defect was found in the three frozen proofs at their stated hypotheses.
The checked conclusion is the full-surplus detector theorem and its stated
unrestricted deformation, not the whole Friedland conjecture. The new
all-width tail is obtained only after the independent exact point-count
and width-one-border arguments, with their source hypotheses retained.
