# Finite deformation: faithful RECT-H2 stage 5

Pinned original: Friedland/Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md, §3 and §5. Base 0775fae28f8a3e93ab583372bcb5477c6b556072.

The new module implements the original stack-and-lift step, using CommonBorderGlue.surjectivity_polynomial on the transpose. Multiplication by the parameter excludes zero. The extra projected equation is derived from C₀*A=0 and cancellation, rather than assumed as independent geometry. The diagonal detector is retained.

- nonzero_specialization: finite nonzero specialization of an injective polynomial matrix.
- finite_lift: stacked primary and implied auxiliary equations, with common zero kernel at parameter zero.
- projected_kernel: actual cokernel projection and cancellation.
- projected_pencil_lift: original repair and diagonal tests.

Status: source candidate, pending strict GitHub Actions. The geometric witness at parameter zero and the actual conormal identification still require the preceding lemmas of the original proof. No unconditional PaperGates proof or official submission. Square modules and runner are untouched. Prior run #4: 48961278772; PathDimensions strict-warning repair: 0775fae28f8a3e93ab583372bcb5477c6b556072.
