# Dependency graph

At start: [main e35524cf](https://github.com/miracleyacchi-lab/open-math-research/commit/e35524cf17c2119f144ce8b34baedb92db879289), common ledger blob `f9aa4685944899c864e0fd1ab07a9754e99a0147`, trace blob `fc0d9d617a4a6ff7e4709133a48c47eaed20dbfd`. Read [the prior H3 ledger](../all-equality-and-negative-transfer/LEDGER.md), [Friedland’s paper](https://arxiv.org/abs/0805.3777), [the original induction paper](https://www.ams.org/tran/2009-361-02/S0002-9947-08-04725-9/S0002-9947-08-04725-9.pdf) and [the original H3 step](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). The last two are context, not assumptions of nondefectivity.

- Wide even: [proportional graph loss and literal tangent bridge](../all-equality-and-negative-transfer/PROOF.md) plus [sliced matching](../sliced-matching-transfer/PROOF.md) → [wide even non-equality proof](WIDE_EVEN.md).
- Negative maps: [single](../all-equality-and-negative-transfer/NEGATIVE_TRANSFER.md) and [multiple](../all-equality-and-negative-transfer/MULTI_NEGATIVE_TRANSFER.md) → [perfect mixed construction](PERFECT_MIXED.md), independently of the following extension.
- Negative maps for arbitrary donor counts: the same two prior lemmas → [unbounded donor estimate](UNBOUNDED_DONORS.md) → [variable ratios](VARIABLE_RATIOS.md) → [adjacent transfer](ADJACENT_TRANSFER.md) → [cyclic cross completion](CYCLIC_TRANSFER.md).
- Bounded: [Macaulay/contact sweep](../all-equality-and-negative-transfer/BOUNDED_MACAULAY.md) → [saturation/flag](BOUNDED_SATURATION.md) → [exact gain](BOUNDED_GAIN.md) and [small constants](BOUNDED_SMALL.md); [extra corollaries](BOUNDED_COROLLARIES.md) need only the saturation inequality for the gap, and have a separate incidence proof for alternating compression.
- Common high ranks: [movement and contact identities](../uniform-high-rank-contact/PROOF.md) plus [prior shadow](../all-equality-and-negative-transfer/CONTACT_SHADOW.md) → [refinements](CONTACT_REFINEMENTS.md). Independently [degree-four macro estimate](../all-equality-and-negative-transfer/CONTACT_DEGREE_FOUR.md) → [sharper bound](CONTACT_SHARPER.md).
- Provenance: no earlier theorem superseded without proof, no absolute rank cutoff, no blanket claim about novelty relative to all archived branches or about official verification.

- [Dual submersion](DUAL_SUBMERSION.md) uses only the generic left labels and the preceding quotient/tangent identification; [full-projection boundary](FULL_PROJECTION_BOUNDARY.md) uses the original contact-lift identities, with a separate direct-sum packing.

- [Cyclic carry](CYCLIC_CARRY.md) uses the same exterior-label argument with independent partial rectangles and a literal two-target, separately normalized star splitting.

- [Odd wide proof](WIDE_ODD.md) uses [overlap bridges](OVERLAP_BRIDGES.md), the even scalar gate, and its own allocation and actual tangent specialization.

- [All-ranks band](ALL_RANKS_BAND.md) combines the preceding dual submersion, vertical contact shadow and movement bound. No extrapolation from finite tests.

Concurrent repository readback: [positive-even-residual band](../positive-even-residual-band/PROOF.md) was added while this packet was in preparation. The overlapping even cases are not counted twice. The odd proof, the additional global carries and the all-ranks band have their own derivations here.
