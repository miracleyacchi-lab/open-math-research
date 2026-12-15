# Dependencies

Main inspected at 1455c6a042db1ffdec43151b4f129fe12a057983, with both shared ledgers read before work.
Exact target [rectangular H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3)
and original [Friedland](https://arxiv.org/abs/0805.3777).

- Coupled and half-residue proofs: prior COUPLED_RAY.md at 1455c6a042db1ffdec43151b4f129fe12a057983 (only precursor, no extra rank assumed); actual normal graph and linear Hall--Rado in Friedland/Research/2026-12-04/multiple-cut-gale/PROOF.md, blob ce60231807e53e197fd3cd7c1a4c71a4fe1a6fe1. The actual (d)-planes are chosen by real graph cuts, not assumed abstractly independent. Full normal sums for the optional one-row half-residue tail: 2026-12-04/full-normal-sums-gale-period/PROOF.md (blob 4e370fc28a8264731b8e5bf8038393db13f7fd6b).
- The Fourier proof uses the algebraic spectral-open method of these same constructions but proves its new actual (Q_2) rows, polynomial quotient, Fourier intervals and full block budget explicitly. It does not apply the old small-normal span theorem at (d=b-1).
- All claims use the previously pinned Gale-to-original-tangent correspondence and maximal-minor interpolation for the integer grid. No Lean/official acceptance or archive-wide reproof.
