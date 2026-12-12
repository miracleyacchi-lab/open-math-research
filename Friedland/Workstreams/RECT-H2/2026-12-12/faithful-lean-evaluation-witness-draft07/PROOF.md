# Canonical §2.1 explicit witness and stack kernel
Pinned main read 9803f1d3be2502cbc3cc8af4141b4d666bb66b60. Canonical proof 2c864453 read in full; §0 and §6 checked against route. All nine direct dependency commit paths identified; transitive independent audit remains incomplete. No new mathematical construction.

The original columns s² e_i + e_(i+1) have leading coefficient coordinate inclusion. At any s, row j+1 reads the jth coefficient plus a possible s² times the next coefficient. Descend from the final row to show injectivity. The explicit witness works at s=0 too. This implements the given witness, not the projective-incidence openness theorem.

| Paper paragraph | Lean declaration | status |
|---|---|---|
| §2.1 leading rank witness | leading_injective | written, uncompiled |
| §2.1 pointwise rank witness | witness_row_of_later_zero, witness_injective, simultaneous_witness | written, uncompiled |
| §2.1 independent evaluations, common annihilator | stack_kernel_iff | written, uncompiled |
| §2.1 literal [U, LU, L²U] rows | evaluationRow_pair | written, uncompiled |

DAG: canonical §2(a) Fourier bands and §2(b) castling -> §2.1 generic reflection + quadratic chart. Witness + projective nonempty open (missing) + draft05 regularity/annihilator + finite-exclusion selection -> independent row basis extraction (missing) -> actual stacked kernel (this draft) -> structured rank (missing) -> §3 combined elimination -> §4 HIGH/LOW selected repairs -> §5 actual-factor/diagonal Hall-Rado/finite deformation -> §6 gluing and exact finite grid. Outside strip uses f1228468 and its pinned dependencies. All five geometric gates in PaperAssembly still need unconditional implementation. Existing finite-grid, castling fixed identity, weighted charts, diagonal factorization, arithmetic and gluing modules are retained.

Next: formalize projective incidence closedness or faithful polynomial-minor openness for this original witness, then exact independent row basis extraction and reflected rank. No alternative proof or new coefficient search.
