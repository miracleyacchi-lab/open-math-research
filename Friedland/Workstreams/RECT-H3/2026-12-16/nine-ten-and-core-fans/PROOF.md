# Nine and ten rows and unimodular core fans

Use strict rectangular H3 with 4≤a≤b<c<(a−1)(b−1), L=a+b−2, R=ceil(abc/(L+c)) and E=ab−R.

1. **M+C: every admissible (b,c) for a=9,10.** For b≤64 use [narrow](narrow.md). For b≥65 use [FLANK9](FLANK9.md) and [FLANK10](FLANK10.md), the short/diagonal/third-width theorems, and the previously verified low-gap and new seam extensions. The charged record applies at both support branches at the last analytic flank. At a=10 the fresh-radial projection preserves the moving fibre by recovering S from all original projected intersections; no extra genericity or rank bound is imposed.
2. **M+C: every admissible c for 9≤a≤24,b≥600.** For c≤L or E≤3b use the archived results. For 0<c−L≤3b/4 use NINE_TWENTYFOUR; the adjoining range up to c=2L−6 is [SEAM_9_24](SEAM_9_24.md). For c≥2L−5 use [CORE_FANS](CORE_FANS.md). Its fixed auxiliary matrices, determinant-one subdivisions, and actual slot lifts give dominance at arbitrary width rather than sampled ranks for rectangular formats.
The exact finite proof uses 1,127 maximal-c tangent witnesses in total for the two first axes after independent integer gates; no inference to larger b uses those witness samples. Hence the residual first axes start at a=11.

In every proved branch a literal maximal tangent minor has integer coefficients of total degree at most 2abc. Repeated interpolation gives the required integer-grid witness; dimension counting gives generic rank exactly R. The inclusive upper equality is proved separately in the inherited boundary result. The full conjecture and unrestricted Gale branch are still open.
