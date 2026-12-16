# FORTYEIGHT §3: free radial owners, arbitrary cuts

This addendum uses the fixed FORTYEIGHT paper at
`58927f725f961e631b70391e5c009c50cb93fe14`, MIXED_GROWTH §4 at
`b505b83240697dd4a9fd9153709471ad18f56122`, and the verified
FortyEightProducts arm. Compile after ContactOpen and FortyEightProducts
in this order: FortyEightOwnerProjector, Witness, Generic, Elim, Cuts
(all five names begin with FortyEightOwner). Lean 4.33.1, mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, -j1 -M3000
-DwarningAsError=true, success and named axiom logs attached.

M/local: For freely parameterized owner matrices Aᵢ of sizes pᵢ × a
with pᵢ+q ≤ a over an infinite field, generic_owner_cuts gives a
nonempty principal open on their actual parameters. There the rank of
pointwise products of forms surviving in the annihilators of the owner
rows satisfies B'ₘ ≥ (Bₘ − Bₘ₋₁ Σ h'ᵢ)₊ simultaneously for all cuts.
No independent genericity of the surviving subspaces is required.

The polynomial projector det(AAᵀ)I − Aᵀ adj(AAᵀ)A kills the owner rows.
Each selected sublist has a coordinate witness; the corresponding
principal opens meet, and a constant auxiliary slice removes the free
candidate forms from the parameter space. The joint-position condition
of the earlier local lemma is therefore no longer an extra assumption
on parent planes derived from freely varying owner blocks.

O: This is not the global contact estimate, the outside-label evaluation
bound, or largeFirst. The free-coordinate hypothesis must hold on each
actual disjoint tuple when applying the result. The named axiom checks
are separate from independent kernel replay.

Further checked file: FortyEightOwnerLabels imports FortyEightOwnerCuts.
Its theorem generic_labels discharges the free-coordinate premise for
arbitrary injective placement of rows (Σ i, Fin (p i)) ↪ Fin r. It
supplies a single nonempty principal open in the actual r × a coordinates
on which all dimensions a−pᵢ are exact and the bound holds for every
positive length and every ordered tuple of distinct columns. It neither
chooses fresh marks per tuple nor requires a general-position condition
on any subsequent cut. The incidence, outside evaluation and mixed-growth
iteration needed for H3 remain separate.
