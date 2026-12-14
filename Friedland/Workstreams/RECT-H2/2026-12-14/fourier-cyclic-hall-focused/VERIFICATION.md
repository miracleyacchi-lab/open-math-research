# RECT-H2 cyclic Hall focused registration (2026-12-14 JST)

Exact target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2. Official definition reread at blob e14cfa345c4ce68b585750a8d302e50e45d18b4e; related reduction PR 184372 open and unmerged. This is not an unconditional target proof.

Source: cdf0c916c12772c4d259d2aad4864ec9f3d29635, two-fourier-cyclic-band-repair/PROOF.md §3. Reuse the existing local draft from turn 40 unchanged; blob 16ee1f7b9e021ea40e52431c2907ede21e72ae7f, SHA256 f07cf8cd735050681f0213fe1b360fa3f7e4074b5b137bff68416eb9c1217a01. No new geometry. The original assembled paper is pinned at 2c864453cf1c21eb6a62743121b5834ac26ce89e.

DAG: FourierDensity -> FourierIntervalHall -> FourierCyclicHall -> actual balanced chart counts and pair orbit -> matched minors and Fourier rank -> castling / structured three products -> secondary HIGH/LOW repair -> actual Laurent prescription, diagonal Rado, finite deformation -> common factors, grid and exact H2. The determinant chain FourierCyclicSwap -> FourierCyclicOrder is separate.

Declaration mapping: cutCoord_lt and cutCoord_injective implement the chart; gap_coord and edge_iff_linear establish ordinary intervals after a cut; mem_neighbors and image_neighbors transport the union; cyclic_hall_count applies the full-orbit/omitted-position dichotomy; cyclic_matching applies finite Hall; cyclic_matching_of_density uses the mixed-density bound. Its actual balanced chart hypotheses remain open.

Verification: focused run 49175574232 job 151276194202 reports success for exact snapshot/scope, strict scoped build, independent kernel and axiom checks of FourierIntervalHall. No new compilation/kernel/axiom claim for FourierCyclicHall. No complete dependency-closure verification claim. Local git DNS failed and Lean unavailable; full guard scripts not run locally. Root import uniqueness and size, restricted paths and matching blob checked before publication. All remaining original pinned dependencies and official checker not freshly fully audited; no submission. Keep FourierBalancedOrbit local until this frontier is checked.
