# Fixed dependencies and scope

Base `992ce2b8aaf980c30f398ae8af1ee88a1555aaf0` in `miracleyacchi-lab/open-math-research`.

- EVEN_FOUR imports the [all-format c=L boundary](../diagonal-threshold-and-larger-defect-free-band/BOUNDARY.md) for its endpoint only, and the genuine dominant Jacobian/maximal-minor grid lift. ODD_FOUR_GATE reuses its actual two-plane first-derivative and interpolation arguments, with the extra endpoint cases proved here.
- RADIAL_EXTENSION: [primitive block](../quadratic-aspect-and-primitive-negative-path/PRIMITIVE_BLOCK.md), [fresh first-factor quotient](../quadratic-aspect-and-primitive-negative-path/FRESH_AXIS.md), [MULTICAST](../bounded-gale-closure-and-extended-negative-routing/MULTICAST.md) and [FREE_M](../all-c-coverage-and-mixed-hessian/FREE_M.md) for the local base incidence estimates. Ordered even cross packets use the ordinary star construction underlying [NEGATIVE_BEYOND](../contact-planes-and-global-negative-peeling/NEGATIVE_BEYOND.md). The [previous residual](../all-c-coverage-and-mixed-hessian/RESIDUAL.md) tested a *bounded disjoint-cluster* construction; the new proof does not contradict that obstruction.
- GENERIC_PINNING uses the radial-only completion after establishing a separate surjective normal map. No arbitrary residue-class base is assumed to exist.
- POSITIVE_T45 uses G28 arithmetic and G31 from [low-positive-affine-classes](../low-positive-affine-classes/PROOF.md), [WIDE_ODD and O1](../non-equality-routing-and-bounded-obstructions/LEDGER.md), and [SHORT_AXIS_3A](../quadratic-aspect-and-primitive-negative-path/SHORT_AXIS_3A.md). Its new top-rank and matching arguments supplement, rather than assume, the non-wide case.

Historical ledger, proof trace, non-equality routing, diagonal, small positive-offset and G31 packages were reviewed at the base. All results are paper proofs, with separately labeled arithmetic and finite-field checks; no Lean or official submission.
